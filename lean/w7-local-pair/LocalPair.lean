import Init

/-!
Singleton intersections in phase-free stabilizer label spaces.
The scalar interface records just the identities used below.
-/

namespace LocalPair

structure Scalars (F : Type) where
  zero : F
  add : F → F → F
  mul : F → F → F
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  mul_zero : ∀ x, mul x zero = zero
  zero_mul : ∀ x, mul zero x = zero
  comm : ∀ x y, mul x y = mul y x
  medial : ∀ x y z t, mul (mul x y) (mul z t) = mul (mul x z) (mul y t)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  factors : ∀ x y, mul x y = zero → x = zero ∨ y = zero

abbrev Label (F : Type) := F × F
abbrev Word (I F : Type) := I → Label F
abbrev Code (I F : Type) := Word I F → Prop

variable {F I : Type} (K : Scalars F)

def blank : Label F := (K.zero, K.zero)

def Parallel (u v : Label F) : Prop :=
  K.mul u.1 v.2 = K.mul u.2 v.1

def DistinctLines (a b c : Label F) : Prop :=
  ¬ Parallel K a b ∧ ¬ Parallel K a c ∧ ¬ Parallel K b c

def OnAxis (u : Label F) : Prop := u.1 = K.zero ∨ u.2 = K.zero

structure Matrix (F : Type) where
  top : Label F
  bot : Label F

def dot (a u : Label F) : F :=
  K.add (K.mul a.1 u.1) (K.mul a.2 u.2)

def act (M : Matrix F) (u : Label F) : Label F :=
  (dot K M.top u, dot K M.bot u)

theorem act_blank (M : Matrix F) : act K M (blank K) = blank K := by
  simp only [act, dot, blank, K.mul_zero, K.add_zero]

theorem expand_dot (a b u v : Label F) :
    K.mul (dot K a u) (dot K b v) =
    K.add
      (K.add (K.mul (K.mul a.1 b.1) (K.mul u.1 v.1))
             (K.mul (K.mul a.1 b.2) (K.mul u.1 v.2)))
      (K.add (K.mul (K.mul a.2 b.1) (K.mul u.2 v.1))
             (K.mul (K.mul a.2 b.2) (K.mul u.2 v.2))) := by
  unfold dot
  rw [K.add_mul, K.mul_add, K.mul_add,
      K.medial a.1 u.1 b.1 v.1, K.medial a.1 u.1 b.2 v.2,
      K.medial a.2 u.2 b.1 v.1, K.medial a.2 u.2 b.2 v.2]

/-- Every matrix carries parallel labels to parallel labels, even if singular. -/
theorem act_parallel (M : Matrix F) {u v : Label F} (h : Parallel K u v) :
    Parallel K (act K M u) (act K M v) := by
  unfold Parallel at h
  have hx : K.mul u.1 v.2 = K.mul v.1 u.2 := h.trans (K.comm _ _)
  have hz : K.mul u.2 v.1 = K.mul v.2 u.1 := h.symm.trans (K.comm _ _)
  change K.mul (dot K M.top u) (dot K M.bot v) =
    K.mul (dot K M.bot u) (dot K M.top v)
  rw [K.comm (dot K M.bot u) (dot K M.top v), expand_dot, expand_dot,
      K.comm u.1 v.1, K.comm u.2 v.2, hx, hz]

/-- Matrices are indexed at the source. Site indices move by send. -/
structure Frame (K : Scalars F) (I : Type) where
  send : I → I
  back : I → I
  back_send : ∀ i, back (send i) = i
  send_back : ∀ j, send (back j) = j
  fwd : I → Matrix F
  rev : I → Matrix F
  rev_fwd : ∀ i x, act K (rev i) (act K (fwd i) x) = x
  fwd_rev : ∀ i x, act K (fwd i) (act K (rev i) x) = x

variable {K} (L : Frame K I)

def move (u : Word I F) : Word I F :=
  fun j => act K (L.fwd (L.back j)) (u (L.back j))

def image (S : Code I F) : Code I F :=
  fun w => ∃ u, S u ∧ move L u = w

theorem move_at (u : Word I F) (i : I) :
    move L u (L.send i) = act K (L.fwd i) (u i) := by
  unfold move
  rw [L.back_send]

theorem act_blank_iff (i : I) (x : Label F) :
    act K (L.fwd i) x = blank K ↔ x = blank K := by
  constructor
  · intro h
    calc
      x = act K (L.rev i) (act K (L.fwd i) x) := (L.rev_fwd i x).symm
      _ = blank K := by rw [h, act_blank]
  · intro h
    rw [h, act_blank]

theorem act_parallel_iff (i : I) (x y : Label F) :
    Parallel K (act K (L.fwd i) x) (act K (L.fwd i) y) ↔ Parallel K x y := by
  constructor
  · intro h
    have e := act_parallel K (L.rev i) h
    rw [L.rev_fwd, L.rev_fwd] at e
    exact e
  · exact act_parallel K (L.fwd i)

variable (K)

/-- The two sums in the symplectic orthogonality equation. -/
def crossSum (u v : Word I F) : List I → F
  | [] => K.zero
  | i :: rest => K.add (K.mul (u i).1 (v i).2) (crossSum u v rest)

structure Subspace (S : Code I F) : Prop where
  contains_zero : S (fun _ => blank K)
  closed_add : ∀ u v, S u → S v →
    S (fun i => (K.add (u i).1 (v i).1, K.add (u i).2 (v i).2))
  closed_scale : ∀ t u, S u →
    S (fun i => (K.mul t (u i).1, K.mul t (u i).2))

structure Stabilizer (sites : List I) (S : Code I F) : Prop where
  once : sites.Nodup
  covers : ∀ i, i ∈ sites
  linear : Subspace K S
  isotropic : ∀ u v, S u → S v → crossSum K u v sites = crossSum K v u sites

def Apart (q : I) (u v : Word I F) : Prop :=
  ∀ i, i ≠ q → u i = blank K ∨ v i = blank K

def LocalLaw (S : Code I F) : Prop :=
  ∀ q u v, S u → S v → Apart K q u v → Parallel K (u q) (v q)

theorem sum_vanishes (u v : Word I F) (l : List I)
    (h : ∀ i ∈ l, u i = blank K ∨ v i = blank K) :
    crossSum K u v l = K.zero := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [crossSum, tail, K.add_zero]
    rcases h i (by simp) with hi | hi
    · rw [hi]
      exact K.zero_mul _
    · rw [hi]
      exact K.mul_zero _

theorem sum_singleton (q : I) (u v : Word I F) (l : List I)
    (hn : l.Nodup) (hq : q ∈ l) (h : Apart K q u v) :
    crossSum K u v l = K.mul (u q).1 (v q).2 := by
  induction l with
  | nil => simp at hq
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hq with e | hq'
    · subst i
      have tail := sum_vanishes K u v l (by
        intro j hj
        apply h j
        intro he
        subst j
        exact hi hj)
      rw [crossSum, tail, K.add_zero]
    · have ne : i ≠ q := by
        intro e
        subst i
        exact hi hq'
      have hz : K.mul (u i).1 (v i).2 = K.zero := by
        rcases h i ne with hu | hv
        · rw [hu]
          exact K.zero_mul _
        · rw [hv]
          exact K.mul_zero _
      rw [crossSum, hz, K.zero_add]
      exact ih hl hq'

theorem stabilizer_local {sites : List I} {S : Code I F}
    (h : Stabilizer K sites S) : LocalLaw K S := by
  intro q u v hu hv off
  have flip : Apart K q v u := fun i hi => (off i hi).symm
  have e := h.isotropic u v hu hv
  rw [sum_singleton K q u v sites h.once (h.covers q) off,
      sum_singleton K q v u sites h.once (h.covers q) flip] at e
  exact e.trans (K.comm _ _)

/-- A nonzero label and a partner at the same site, disjoint elsewhere.
No proportionality assumption is needed on the partner. -/
def Witness (S : Code I F) (q : I) (a : Label F) : Prop :=
  a ≠ blank K ∧ ∃ u v, S u ∧ S v ∧ u q = a ∧ v q ≠ blank K ∧ Apart K q u v

def Three (S : Code I F) (q : I) : Prop :=
  ∃ a b c, DistinctLines K a b c ∧
    Witness K S q a ∧ Witness K S q b ∧ Witness K S q c

variable {K}

theorem apart_move (q : I) (u v : Word I F) :
    Apart K (L.send q) (move L u) (move L v) ↔ Apart K q u v := by
  constructor
  · intro h i hi
    have ne : L.send i ≠ L.send q := by
      intro e
      apply hi
      have g := congrArg L.back e
      rw [L.back_send, L.back_send] at g
      exact g
    have p := h (L.send i) ne
    rw [move_at, move_at, act_blank_iff, act_blank_iff] at p
    exact p
  · intro h j hj
    have ne : L.back j ≠ q := by
      intro e
      apply hj
      exact (L.send_back j).symm.trans (congrArg L.send e)
    rcases h (L.back j) ne with hu | hv
    · exact Or.inl ((act_blank_iff L (L.back j) (u (L.back j))).mpr hu)
    · exact Or.inr ((act_blank_iff L (L.back j) (v (L.back j))).mpr hv)

/-- This property survives arbitrary invertible local maps, even when
the full symplectic sum need not be invariant. -/
theorem local_image {S : Code I F} (h : LocalLaw K S) :
    LocalLaw K (image L S) := by
  intro j w t hw ht off
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨v, hv, rfl⟩ := ht
  have off' : Apart K (L.send (L.back j)) (move L u) (move L v) := by
    rw [L.send_back]
    exact off
  have orig := (apart_move L (L.back j) u v).mp off'
  exact act_parallel K (L.fwd (L.back j)) (h (L.back j) u v hu hv orig)

theorem witness_move {S T : Code I F} {q : I} {a : Label F}
    (inc : ∀ u, S u → T (move L u)) (w : Witness K S q a) :
    Witness K T (L.send q) (act K (L.fwd q) a) := by
  obtain ⟨ha, u, v, hu, hv, e, nz, off⟩ := w
  refine ⟨fun h => ha ((act_blank_iff L q a).mp h),
          move L u, move L v, inc u hu, inc v hv, ?_, ?_, (apart_move L q u v).mpr off⟩
  · rw [move_at, e]
  · rw [move_at]
    exact fun h => nz ((act_blank_iff L q (v q)).mp h)

theorem three_move {S T : Code I F} {q : I}
    (inc : ∀ u, S u → T (move L u)) (w : Three K S q) :
    Three K T (L.send q) := by
  obtain ⟨a, b, c, ⟨hab, hac, hbc⟩, wa, wb, wc⟩ := w
  refine ⟨act K (L.fwd q) a, act K (L.fwd q) b, act K (L.fwd q) c,
          ?_, witness_move L inc wa, witness_move L inc wb, witness_move L inc wc⟩
  exact ⟨fun h => hab ((act_parallel_iff L q a b).mp h),
         fun h => hac ((act_parallel_iff L q a c).mp h),
         fun h => hbc ((act_parallel_iff L q b c).mp h)⟩

variable (K)

def projX (u : Word I F) : Word I F := fun i => ((u i).1, K.zero)
def projZ (u : Word I F) : Word I F := fun i => (K.zero, (u i).2)

def SplitClosed (S : Code I F) : Prop :=
  ∀ u, S u → S (projX K u) ∧ S (projZ K u)

/-- A CSS label space is a Cartesian product of its X and Z codes.
The stabilizer condition supplies linearity and orthogonality. -/
def ProductCode (S : Code I F) : Prop :=
  ∃ X Z : (I → F) → Prop, ∀ u, S u ↔ X (fun i => (u i).1) ∧ Z (fun i => (u i).2)

def CSSStabilizer (S : Code I F) : Prop :=
  (∃ sites, Stabilizer K sites S) ∧ ProductCode S

theorem product_split {S : Code I F} (h0 : S (fun _ => blank K))
    (h : ProductCode S) : SplitClosed K S := by
  obtain ⟨X, Z, e⟩ := h
  have z := (e _).mp h0
  intro u hu
  have p := (e u).mp hu
  exact ⟨(e (projX K u)).mpr ⟨p.1, z.2⟩, (e (projZ K u)).mpr ⟨z.1, p.2⟩⟩

theorem split_product {S : Code I F} (lin : Subspace K S)
    (h : SplitClosed K S) : ProductCode S := by
  refine ⟨fun x => S (fun i => (x i, K.zero)),
          fun z => S (fun i => (K.zero, z i)), ?_⟩
  intro u
  constructor
  · exact h u
  · intro p
    have e := lin.closed_add (projX K u) (projZ K u) p.1 p.2
    simp only [projX, projZ, K.add_zero, K.zero_add] at e
    exact e

/-- Both projected words must still commute locally with the partner.
As the partner is nonzero at q, this excludes a mixed label. -/
theorem witness_axis {S : Code I F} {q : I} {a : Label F}
    (law : LocalLaw K S) (css : SplitClosed K S) (w : Witness K S q a) :
    OnAxis K a := by
  obtain ⟨_, u, v, hu, hv, rfl, nz, off⟩ := w
  have offX : Apart K q (projX K u) v := by
    intro i hi
    rcases off i hi with e | e
    · left
      simp only [projX, e, blank]
    · exact Or.inr e
  have offZ : Apart K q (projZ K u) v := by
    intro i hi
    rcases off i hi with e | e
    · left
      simp only [projZ, e, blank]
    · exact Or.inr e
  have x := law q (projX K u) v (css u hu).1 hv offX
  have z := law q (projZ K u) v (css u hu).2 hv offZ
  change K.mul (u q).1 (v q).2 = K.mul K.zero (v q).1 at x
  change K.mul K.zero (v q).2 = K.mul (u q).2 (v q).1 at z
  rw [K.zero_mul] at x z
  rcases K.factors _ _ x with hx | hvz
  · exact Or.inl hx
  rcases K.factors _ _ z.symm with hz | hvx
  · exact Or.inr hz
  · exact False.elim (nz (Prod.ext hvx hvz))

theorem same_zero_x {u v : Label F} (e : u.1 = K.zero) (f : v.1 = K.zero) :
    Parallel K u v := by
  unfold Parallel
  rw [e, f, K.zero_mul, K.mul_zero]

theorem same_zero_z {u v : Label F} (e : u.2 = K.zero) (f : v.2 = K.zero) :
    Parallel K u v := by
  unfold Parallel
  rw [e, f, K.mul_zero, K.zero_mul]

theorem three_axes_impossible {a b c : Label F} (d : DistinctLines K a b c)
    (ha : OnAxis K a) (hb : OnAxis K b) (hc : OnAxis K c) : False := by
  obtain ⟨ab, ac, bc⟩ := d
  rcases ha with ax | az
  · rcases hb with bx | bz
    · exact ab (same_zero_x K ax bx)
    · rcases hc with cx | cz
      · exact ac (same_zero_x K ax cx)
      · exact bc (same_zero_z K bz cz)
  · rcases hb with bx | bz
    · rcases hc with cx | cz
      · exact bc (same_zero_x K bx cx)
      · exact ac (same_zero_z K az cz)
    · exact ab (same_zero_z K az bz)

theorem three_obstruction {S : Code I F} {q : I} (law : LocalLaw K S)
    (w : Three K S q) : ¬ SplitClosed K S := by
  intro css
  obtain ⟨a, b, c, d, wa, wb, wc⟩ := w
  exact three_axes_impossible K d (witness_axis K law css wa)
    (witness_axis K law css wb) (witness_axis K law css wc)

variable {K}

/-- Exact image statement from the source stabilizer alone. -/
theorem no_split_image {sites : List I} {S : Code I F} {q : I}
    (stab : Stabilizer K sites S) (w : Three K S q) :
    ¬ SplitClosed K (image L S) := by
  have inc : ∀ u, S u → image L S (move L u) := fun u hu => ⟨u, hu, rfl⟩
  exact three_obstruction K (local_image L (stabilizer_local K stab)) (three_move L inc w)

theorem no_product_image {sites : List I} {S : Code I F} {q : I}
    (stab : Stabilizer K sites S) (w : Three K S q) :
    ¬ ProductCode (image L S) := by
  have h0 : image L S (fun _ => blank K) := by
    refine ⟨fun _ => blank K, stab.linear.contains_zero, ?_⟩
    funext j
    exact act_blank K (L.fwd (L.back j))
  exact fun h => no_split_image L stab w (product_split K h0 h)

/-- Even without source isotropy, the six transformed rows cannot all
belong to any CSS stabilizer. Here commutation comes from the target. -/
theorem no_css_container {S T : Code I F} {q : I} (w : Three K S q)
    (css : CSSStabilizer K T) : ¬ (∀ u, S u → T (move L u)) := by
  intro inc
  obtain ⟨⟨sites, stab⟩, prod⟩ := css
  exact three_obstruction K (stabilizer_local K stab) (three_move L inc w)
    (product_split K stab.linear.contains_zero prod)

theorem no_css_image {S : Code I F} {q : I} (w : Three K S q) :
    ¬ CSSStabilizer K (image L S) := by
  intro css
  exact no_css_container L w css (fun u hu => ⟨u, hu, rfl⟩)

/-- Preservation of the local alternating form, with subtraction moved
across the equality. In prime dimension this is the label action used
for local Cliffords. The frame already includes a site permutation. -/
def Symplectic (A : Frame K I) : Prop :=
  ∀ i x y, K.add (K.mul (act K (A.fwd i) x).1 (act K (A.fwd i) y).2)
                 (K.mul x.2 y.1) =
           K.add (K.mul (act K (A.fwd i) x).2 (act K (A.fwd i) y).1)
                 (K.mul x.1 y.2)

variable (K)

def LCtoCSS (S : Code I F) : Prop :=
  ∃ A : Frame K I, Symplectic A ∧ CSSStabilizer K (image A S)

theorem non_lc_css {S : Code I F} {q : I} (w : Three K S q) :
    ¬ LCtoCSS K S := by
  intro h
  obtain ⟨A, _, css⟩ := h
  exact no_css_image A w css

end LocalPair
