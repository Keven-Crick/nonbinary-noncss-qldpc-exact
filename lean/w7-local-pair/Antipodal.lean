import LocalPair

namespace LocalPair

/-!
Seven marked offsets. The check looks at actual translated positions.
Positive and negative marks may carry different representatives.
-/

inductive Mark where
  | center | posA | negA | posB | negB | posC | negC
  deriving DecidableEq

structure Shape (I : Type) where
  origin : I
  add : I → I → I
  neg : I → I
  a : I
  b : I
  c : I

abbrev Pattern (I : Type) := List (I × Mark)
abbrev Coloring (F : Type) := Mark → Label F

variable {I F : Type}

def footprint (G : Shape I) (g : I) : Pattern I :=
  [(g, .center),
   (G.add g G.a, .posA), (G.add g (G.neg G.a), .negA),
   (G.add g G.b, .posB), (G.add g (G.neg G.b), .negB),
   (G.add g G.c, .posC), (G.add g (G.neg G.c), .negC)]

def labelAt (K : Scalars F) (p : Coloring F) : Option Mark → Label F
  | none => blank K
  | some m => p m

variable [DecidableEq I]

def markAt (i : I) : Pattern I → Option Mark
  | [] => none
  | (j, m) :: tail => if i = j then some m else markAt i tail

def translate (K : Scalars F) (G : Shape I) (p : Coloring F) (g : I) : Word I F :=
  fun i => labelAt K p (markAt i (footprint G g))

def PairCheck (G : Shape I) (s : I) (plus minus : Mark) : Prop :=
  markAt G.origin (footprint G (G.neg s)) = some plus ∧
  markAt G.origin (footprint G s) = some minus ∧
  (footprint G (G.neg s)).all (fun t =>
    decide (t.1 = G.origin ∨ markAt t.1 (footprint G s) = none)) = true

def Checked (G : Shape I) : Prop :=
  PairCheck G G.a .posA .negA ∧
  PairCheck G G.b .posB .negB ∧
  PairCheck G G.c .posC .negC

def ThreeColors (K : Scalars F) (p : Coloring F) : Prop :=
  DistinctLines K (p .posA) (p .posB) (p .posC) ∧
  (p .posA ≠ blank K ∧ p .negA ≠ blank K) ∧
  (p .posB ≠ blank K ∧ p .negB ≠ blank K) ∧
  (p .posC ≠ blank K ∧ p .negC ≠ blank K)

theorem mark_present (i : I) (l : Pattern I) (h : markAt i l ≠ none) :
    ∃ m, (i, m) ∈ l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons p tail ih =>
    obtain ⟨j, k⟩ := p
    by_cases e : i = j
    · subst j
      exact ⟨k, by simp⟩
    · rw [markAt, ite_eq_right (fun he => False.elim (e he))] at h
      obtain ⟨m, hm⟩ := ih h
      exact ⟨m, List.mem_cons_of_mem _ hm⟩

theorem pair_apart (K : Scalars F) (G : Shape I) (p : Coloring F)
    {s : I} {plus minus : Mark} (h : PairCheck G s plus minus) :
    Apart K G.origin (translate K G p (G.neg s)) (translate K G p s) := by
  intro i hi
  by_cases e : markAt i (footprint G (G.neg s)) = none
  · left
    simp only [translate, e, labelAt]
  · right
    obtain ⟨m, hm⟩ := mark_present i _ e
    have hc : i = G.origin ∨ markAt i (footprint G s) = none :=
      of_decide_eq_true (List.all_eq_true.mp h.2.2 (i, m) hm)
    have miss := hc.resolve_left hi
    simp only [translate, miss, labelAt]

theorem pair_witness (K : Scalars F) (G : Shape I) (p : Coloring F)
    {S : Code I F} (rows : ∀ g, S (translate K G p g))
    {s : I} {plus minus : Mark} (h : PairCheck G s plus minus)
    (nz : p plus ≠ blank K ∧ p minus ≠ blank K) :
    Witness K S G.origin (p plus) := by
  refine ⟨nz.1, translate K G p (G.neg s), translate K G p s,
          rows _, rows _, ?_, ?_, pair_apart K G p h⟩
  · simp only [translate, h.1, labelAt]
  · simpa only [translate, h.2.1, labelAt] using nz.2

theorem three_translates (K : Scalars F) (G : Shape I) (p : Coloring F)
    {S : Code I F} (rows : ∀ g, S (translate K G p g))
    (geom : Checked G) (colors : ThreeColors K p) : Three K S G.origin := by
  obtain ⟨ga, gb, gc⟩ := geom
  obtain ⟨d, a, b, c⟩ := colors
  exact ⟨p .posA, p .posB, p .posC, d,
         pair_witness K G p rows ga a, pair_witness K G p rows gb b,
         pair_witness K G p rows gc c⟩

/-- All finite linear combinations of the translated rows. -/
inductive Span (K : Scalars F) (G : Shape I) (p : Coloring F) : Word I F → Prop
  | row (g : I) : Span K G p (translate K G p g)
  | zero : Span K G p (fun _ => blank K)
  | add {u v} : Span K G p u → Span K G p v →
      Span K G p (fun i => (K.add (u i).1 (v i).1, K.add (u i).2 (v i).2))
  | scale (t : F) {u} : Span K G p u →
      Span K G p (fun i => (K.mul t (u i).1, K.mul t (u i).2))

theorem span_subspace (K : Scalars F) (G : Shape I) (p : Coloring F) :
    Subspace K (Span K G p) where
  contains_zero := .zero
  closed_add := fun _ _ hu hv => .add hu hv
  closed_scale := fun t _ hu => .scale t hu

theorem span_three (K : Scalars F) (G : Shape I) (p : Coloring F)
    (geom : Checked G) (colors : ThreeColors K p) : Three K (Span K G p) G.origin :=
  three_translates K G p (fun g => Span.row (K := K) (G := G) (p := p) g) geom colors

theorem translates_no_product {K : Scalars F} (L : Frame K I) (G : Shape I)
    (p : Coloring F) {S : Code I F} {sites : List I} (stab : Stabilizer K sites S)
    (rows : ∀ g, S (translate K G p g)) (geom : Checked G) (colors : ThreeColors K p) :
    ¬ ProductCode (image L S) :=
  no_product_image L stab (three_translates K G p rows geom colors)

end LocalPair
