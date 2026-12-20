import Init

namespace Binary
set_option maxHeartbeats 3000000
abbrev P := Bool × Bool
abbrev M := P × P

def O : P := (false,false)
def X : P := (true,false)
def Z : P := (false,true)
def Y : P := (true,true)
def zero : M := (O,O)
def ident : M := (X,Z)
def plus (u v : P) : P := (u.1 ^^ v.1, u.2 ^^ v.2)
def sp (u v : P) : Bool := (u.1 && v.2) ^^ (u.2 && v.1)
def act (a : M) (p : P) : P :=
  ((a.1.1 && p.1) ^^ (a.2.1 && p.2), (a.1.2 && p.1) ^^ (a.2.2 && p.2))
def det (a : M) : Bool := sp a.1 a.2
def tr (a : M) : Bool := a.1.1 ^^ a.2.2
def rev (a : M) : M := ((a.2.2,a.1.2),(a.2.1,a.1.1))
def good (a : M) : Prop := det a = true
def six : List M := [(X,Z),(X,Y),(Z,X),(Z,Y),(Y,X),(Y,Z)]

theorem exactly_six (a : M) : good a ↔ a ∈ six := by
  unfold good
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem alternating (p : P) : sp p p = false := by
  rcases p with ⟨i,j⟩
  cases i <;> cases j <;> decide

theorem local_form (a : M) (p q : P) :
    sp (act a p) (act a q) = (det a && sp p q) := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  rcases p with ⟨x,z⟩
  rcases q with ⟨u,v⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases x <;> cases z <;>
    cases u <;> cases v <;> decide

theorem local_inverse (a : M) (p : P) : det a = true → act (rev a) (act a p) = p := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  rcases p with ⟨x,z⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases x <;> cases z <;> decide

theorem preserves_weight (a : M) (h : good a) (p : P) : act a p = O ↔ p = O := by
  constructor
  · intro e
    have g := local_inverse a p h
    rw [e] at g
    simpa [act,O] using g.symm
  · intro e
    rw [e]
    simp [act,O]

def parity {ι : Type} (f : ι → Bool) : List ι → Bool
  | [] => false
  | i::is => f i ^^ parity f is

variable {ι : Type}
abbrev W (ι : Type) := ι → P
abbrev Space (ι : Type) := W ι → Prop

def form (sites : List ι) (u v : W ι) := parity (fun i => sp (u i) (v i)) sites
def commutes (sites : List ι) (u v : W ι) := form sites u v = false
def applyAt (a : ι → M) (u : W ι) : W ι := fun i => act (a i) (u i)

theorem lc_form (a : ι → M) (h : ∀ i, good (a i)) (sites : List ι) (u v : W ι) :
    form sites (applyAt a u) (applyAt a v) = form sites u v := by
  unfold form
  apply congrArg (fun f => parity f sites)
  funext i
  unfold applyAt
  rw [local_form, show det (a i) = true from h i, Bool.true_and]

theorem lc_commutes (a : ι → M) (h : ∀ i, good (a i)) (sites : List ι) (u v : W ι) :
    commutes sites (applyAt a u) (applyAt a v) ↔ commutes sites u v := by
  unfold commutes
  rw [lc_form a h]

theorem reindex_form {κ : Type} (r : κ → ι) (sites : List κ) (u v : W ι) :
    form (sites.map r) u v = form sites (fun j => u (r j)) (fun j => v (r j)) := by
  induction sites with
  | nil => rfl
  | cons i is ih => exact congrArg (fun b => sp (u (r i)) (v (r i)) ^^ b) ih

def keep (p : P) : P := (p.1,false)
def cut (a : M) (p : P) := act (rev a) (keep (act a p))
def projector (a : M) : M := (cut a X,cut a Z)
def rankOne (a : M) : Prop := tr a = true ∧ det a = false

theorem conjugate (a : M) (p : P) : act (projector a) p = cut a p := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  rcases p with ⟨x,z⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases x <;> cases z <;> decide

theorem rank_one_iff (b : M) : rankOne b ↔ b ∈ six.map projector := by
  unfold rankOne
  rcases b with ⟨⟨i,j⟩,⟨k,l⟩⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem projector_trace (a : M) (h : good a) : tr (projector a) = true := by
  have t := (rank_one_iff (projector a)).mpr (List.mem_map.mpr ⟨a,(exactly_six a).mp h,rfl⟩)
  exact t.1

theorem split_axes (a : M) (p : P) : det a = true →
    act a (cut a p) = keep (act a p) ∧ act a (plus p (cut a p)) = (false,(act a p).2) := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  rcases p with ⟨x,z⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases x <;> cases z <;> decide

def Stable (S : Space ι) (a : ι → M) := ∀ u, S u → S (applyAt a u)
-- Closure under the pulled-back X component. On an additive space Z is its complement.
def LC (S : Space ι) := ∃ f : ι → M, (∀ i, good (f i)) ∧ ∀ u, S u → S (fun i => cut (f i) (u i))

theorem complementary (S : Space ι) (add : ∀ u v, S u → S v → S (fun i => plus (u i) (v i)))
    (f : ι → M) (h : ∀ u, S u → S (fun i => cut (f i) (u i))) (u : W ι) (hu : S u) :
    S (fun i => plus (u i) (cut (f i) (u i))) := add _ _ hu (h u hu)

theorem lc_iff_projection (S : Space ι) :
    LC S ↔ ∃ a : ι → M, (∀ i, rankOne (a i)) ∧ Stable S a := by
  constructor
  · rintro ⟨f,h,g⟩
    refine ⟨fun i => projector (f i),?_,?_⟩
    · intro i
      exact (rank_one_iff _).mpr (List.mem_map.mpr ⟨f i,(exactly_six _).mp (h i),rfl⟩)
    · intro u hu
      simpa only [applyAt,conjugate] using g u hu
  · rintro ⟨a,h,g⟩
    have ex : ∀ i, ∃ t, t ∈ six ∧ projector t = a i := fun i =>
      List.mem_map.mp ((rank_one_iff _).mp (h i))
    let f := fun i => Classical.choose (ex i)
    have hf : ∀ i, f i ∈ six ∧ projector (f i) = a i := fun i => Classical.choose_spec (ex i)
    refine ⟨f,fun i => (exactly_six _).mpr (hf i).1,?_⟩
    intro u hu
    have e : (fun i => cut (f i) (u i)) = applyAt a u := by
      funext i
      unfold applyAt
      rw [← (hf i).2,conjugate]
    rw [e]
    exact g u hu

theorem relabel_lc (S : Space ι) {κ : Type} (r : ι → κ) (s : κ → ι)
    (hr : ∀ i, s (r i) = i) (_hs : ∀ j, r (s j) = j) :
    LC (fun v : W κ => S (fun i => v (r i))) ↔ LC S := by
  constructor
  · rintro ⟨f,h,g⟩
    refine ⟨fun i => f (r i),fun i => h (r i),?_⟩
    intro u hu
    have t := g (fun j => u (s j)) (by simp only [hr]; exact hu)
    simpa only [hr] using t
  · rintro ⟨f,h,g⟩
    refine ⟨fun j => f (s j),fun j => h (s j),?_⟩
    intro u hu
    have t := g (fun i => u (r i)) hu
    simpa only [hr] using t

-- End_loc has only the two scalar elements, the dimension-one condition on nonempty sites.
def ScalarOnly (S : Space ι) := ∀ a, Stable S a → (∀ i, a i = zero) ∨ (∀ i, a i = ident)

theorem end_obstruction (S : Space ι) (i : ι) (h : ScalarOnly S) : ¬ LC S := by
  intro lc
  obtain ⟨a,t,g⟩ := (lc_iff_projection S).mp lc
  have e := (t i).1
  rcases h a g with z | z <;> rw [z i] at e <;> exact Bool.false_ne_true e

def Isotropic (sites : List ι) (S : Space ι) := ∀ u v, S u → S v → commutes sites u v
def Weak (sites : List ι) (S : Space ι) (a : ι → M) :=
  ∀ u v, S u → S v → commutes sites (applyAt a u) v

theorem trace_obstruction (sites : List ι) (S : Space ι) (iso : Isotropic sites S)
    (h : ∀ a, Weak sites S a → (∀ i, tr (a i) = true) → False) : ¬ LC S := by
  intro lc
  obtain ⟨a,t,g⟩ := (lc_iff_projection S).mp lc
  exact h a (fun u v hu hv => iso _ _ (g u hu) hv) (fun i => (t i).1)

theorem scalar_warning : tr ident = false ∧ ident ≠ zero := by decide

theorem binary_involution (a : M) : (tr a = false ∧ det a = true) ↔
    (act a a.1 = X ∧ act a a.2 = Z) := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem three_lines (a : M) : sp (act a X) X = false → sp (act a Z) Z = false →
    sp (act a Y) Y = false → a = zero ∨ a = ident := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide


def Witness (S : Space ι) (q : ι) (p : P) := ∃ u v, S u ∧ S v ∧ u q = p ∧ v q = p ∧
  ∀ i, i ≠ q → u i = O ∨ v i = O

section
variable [DecidableEq ι]
theorem localized (q : ι) (sites : List ι) (f : ι → Bool) (h : ∀ i, i ≠ q → f i = false) :
    parity f sites = (parity (fun i => decide (i = q)) sites && f q) := by
  induction sites with
  | nil => rfl
  | cons i is ih =>
    simp only [parity,ih]
    by_cases e : i = q
    · subst i
      rw [show decide (q = q) = true from decide_eq_true rfl]
      cases f q <;> cases parity (fun j => decide (j = q)) is <;> rfl
    · simp [e,h i e]

theorem one_overlap (q : ι) (sites : List ι) (once : parity (fun i => decide (i = q)) sites = true)
    (S : Space ι) (a : ι → M) (weak : Weak sites S a) (p : P) (w : Witness S q p) :
    sp (act (a q) p) p = false := by
  obtain ⟨u,v,hu,hv,eu,ev,off⟩ := w
  let f := fun i => sp (act (a i) (u i)) (v i)
  have van : ∀ i, i ≠ q → f i = false := by
    intro i hi
    rcases off i hi with e | e <;> simp [f,e,sp,act,O]
  have g : parity f sites = false := weak u v hu hv
  rw [localized q sites f van,once,Bool.true_and] at g
  simpa only [f,eu,ev] using g

theorem axis_obstruction (q : ι) (sites : List ι) (once : parity (fun i => decide (i = q)) sites = true)
    (S : Space ι) (iso : Isotropic sites S) (x : Witness S q X) (y : Witness S q Y) (z : Witness S q Z) :
    ¬ LC S := by
  apply trace_obstruction sites S iso
  intro a weak t
  have l := one_overlap q sites once S a weak
  have e := t q
  rcases three_lines (a q) (l X x) (l Z z) (l Y y) with b | b <;> rw [b] at e <;> exact Bool.false_ne_true e

end
-- Removing the common scalar component does not change any trace in characteristic two.
def shift (b : Bool) (a : M) : M := ((a.1.1 ^^ b,a.1.2),(a.2.1,a.2.2 ^^ b))

theorem shift_trace (a : M) (b : Bool) : tr (shift b a) = tr a := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  cases i <;> cases l <;> cases b <;> rfl

theorem shift_action (a : M) (p : P) (b : Bool) :
    act (shift b a) p = if b then plus (act a p) p else act a p := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  rcases p with ⟨x,z⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases x <;> cases z <;> cases b <;> decide

theorem gauge (S : Space ι) (add : ∀ u v, S u → S v → S (fun i => plus (u i) (v i)))
    (a : ι → M) (g : Stable S a) (q : ι) :
    ∃ b : ι → M, Stable S b ∧ (b q).1.1 = false ∧ ∀ i, tr (b i) = tr (a i) := by
  refine ⟨fun i => shift (a q).1.1 (a i),?_,?_,fun i => shift_trace _ _⟩
  · intro u hu
    have e : applyAt (fun i => shift (a q).1.1 (a i)) u =
        if (a q).1.1 then (fun i => plus (applyAt a u i) (u i)) else applyAt a u := by
      funext i
      simp only [applyAt,shift_action]
      cases (a q).1.1 <;> rfl
    rw [e]
    split
    · exact add _ _ (g u hu) hu
    · exact g u hu
  · change ((a q).1.1 ^^ (a q).1.1) = false
    cases (a q).1.1 <;> rfl

theorem gauge_obstruction (sites : List ι) (S : Space ι) (iso : Isotropic sites S)
    (add : ∀ u v, S u → S v → S (fun i => plus (u i) (v i))) (q : ι)
    (h : ∀ b, Weak sites S b → (b q).1.1 = false → (∀ i, tr (b i) = true) → False) : ¬ LC S := by
  intro lc
  obtain ⟨a,t,g⟩ := (lc_iff_projection S).mp lc
  obtain ⟨b,gb,z,e⟩ := gauge S add a g q
  exact h b (fun u v hu hv => iso _ _ (gb u hu) hv) z (fun i => (e i).trans (t i).1)

end Binary
