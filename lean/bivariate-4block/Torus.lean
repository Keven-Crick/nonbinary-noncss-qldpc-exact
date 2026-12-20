import Lift
namespace Binary
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

-- A coordinate carries the three integral shift components on one circle.
-- The formal coefficient list lags is the symplectic cross-correlation with
-- the second argument inverted. Reduce its exponents on both circles at once.
def value (p u : Lag) : Int := u.1*p.1 + u.2.1*p.2.1 + u.2.2*p.2.2
abbrev Point := Int × Int

def residue (m : Point) (p q u : Lag) : Point :=
  (value p u % m.1, value q u % m.2)

def selector (m : Point) (p q : Lag) (t : Point) (u : Lag) : Bool :=
  decide (residue m p q u = t)

def coefficient (m : Point) (p q : Lag) (r s : Row) (t : Point) : Bool :=
  parity (selector m p q t) (lags r s)

theorem torus_commutation (m : Point) (p q : Lag) (i j : Kind) (t : Point) :
    coefficient m p q (wide i) (wide j) t = false ∧
    coefficient m p q (short i) (short j) t = false :=
  ⟨lift_wide _ _ _, lift_short _ _ _⟩

theorem value_diff (p u v : Lag) : value p (diff u v) = value p u - value p v := by
  simp only [value,diff,Int.sub_mul]
  simp only [Int.sub_eq_add_neg,Int.neg_add,Int.add_comm,Int.add_left_comm,Int.add_assoc]

theorem same_mod (a b m : Int) (h : (a-b)%m = 0) : a%m = b%m := by
  calc
    a%m = (a-b+b)%m := by rw [Int.sub_add_cancel]
    _ = b%m := by rw [Int.add_emod,h,Int.zero_add,Int.emod_emod]

-- A detector constant along a displacement includes testing membership in
-- any coset of the generated subgroup. Singleton detectors work at resonance.
def Along (d : Lag) (h : Lag → Bool) : Prop := ∀ u v, diff u v = d → h u = h v

theorem resonant (m : Point) (p q d : Lag) (hd : residue m p q d = (0,0)) (t : Point) :
    Along d (selector m p q t) := by
  intro u v e
  subst d
  have h₁ : value p (diff u v) % m.1 = 0 := congrArg Prod.fst hd
  have h₂ : value q (diff u v) % m.2 = 0 := congrArg Prod.snd hd
  rw [value_diff] at h₁ h₂
  have h : residue m p q u = residue m p q v := by
    unfold residue
    rw [same_mod _ _ _ h₁,same_mod _ _ _ h₂]
  unfold selector
  simp only [h]

theorem short_twin (m : Point) (p q : Lag) (hd : residue m p q (6,2,0) = (0,0))
    (t : Point) (i : Kind) : coefficient m p q badPair (short i) t = false := by
  exact two_fault_collapse _ (resonant m p q _ hd t (6,2,0) (0,0,0) (by decide)) i

inductive PairKind where | forward | backward | vertical

def faults : PairKind → Row
  | .forward => [(2,Y,0,0,0),(3,Y,0,-1,0)]
  | .backward => [(2,Y,0,0,0),(3,Y,0,1,-2)]
  | .vertical => [(0,Z,0,0,0),(1,Z,1,1,0)]

def delta : PairKind → Lag
  | .forward => (1,2,-2)
  | .backward => (1,-2,2)
  | .vertical => (0,1,-2)

def remainderPair : PairKind → Kind → Lag × Lag
  | .forward, .b => ((0,0,-2),(-1,-2,0))
  | .forward, .c => ((0,1,-2),(-1,-1,0))
  | .backward, .b => ((0,0,-2),(-1,2,-4))
  | .backward, .c => ((0,-1,0),(-1,1,-2))
  | .vertical, _ => ((0,0,0),(0,1,-2))
  | _, .a => ((0,0,0),(0,0,0))

theorem no_a (f : PairKind) : oddLags (lags (faults f) (wide .a)) = [] := by
  cases f <;> decide

theorem defect_list (f : PairKind) (i : Kind) (hi : i ≠ .a) :
    oddLags (lags (faults f) (wide i)) = [(remainderPair f i).1,(remainderPair f i).2] := by
  cases i with
  | a => exact (hi rfl).elim
  | b => cases f <;> decide
  | c => cases f <;> decide

theorem defect_step (f : PairKind) (i : Kind) (hi : i ≠ .a) :
    diff (remainderPair f i).1 (remainderPair f i).2 = delta f ∨
    diff (remainderPair f i).2 (remainderPair f i).1 = delta f := by
  cases i with
  | a => exact (hi rfl).elim
  | b => cases f <;> decide
  | c => cases f <;> decide

theorem orbit_cancellation (f : PairKind) (h : Lag → Bool) (hc : Along (delta f) h) (i : Kind) :
    parity h (lags (faults f) (wide i)) = false := by
  rw [← normalize_lags h]
  by_cases e : i = .a
  · subst i
    exact congrArg (parity h) (no_a f)
  · have eq : h (remainderPair f i).1 = h (remainderPair f i).2 := by
      rcases defect_step f i e with r | r
      · exact hc _ _ r
      · exact (hc _ _ r).symm
    rw [defect_list f i e,parity,parity,parity,eq]
    cases h (remainderPair f i).2 <;> rfl

theorem wide_twin (f : PairKind) (m : Point) (p q : Lag) (hd : residue m p q (delta f) = (0,0))
    (t : Point) (i : Kind) : coefficient m p q (faults f) (wide i) t = false :=
  orbit_cancellation f _ (resonant m p q _ hd t) i

theorem example_twin (i : Kind) (t : Point) :
    coefficient (4,8) (-2,1,0) (2,0,1) (faults .forward) (wide i) t = false :=
  wide_twin .forward (4,8) (-2,1,0) (2,0,1) (by decide) t i

variable {ι : Type}
-- Zero gauged homogeneous nullity and inconsistent augmented trace-one test.
def NullZero (sites : List ι) (S : Space ι) (q : ι) :=
  ∀ a, Weak sites S a → (a q).1.1 = false → (∀ i, tr (a i) = false) → ∀ i, a i = zero

def NoAffine (sites : List ι) (S : Space ι) (q : ι) :=
  ∀ a, Weak sites S a → (a q).1.1 = false → (∀ i, tr (a i) = true) → False

theorem affine_exclusion (sites : List ι) (S : Space ι) (q : ι) (iso : Isotropic sites S)
    (add : ∀ u v, S u → S v → S (fun i => plus (u i) (v i))) (h : NoAffine sites S q) :
    ¬ LC S := gauge_obstruction sites S iso add q h

theorem undo_scalar (a : M) (b : Bool) : shift b a = zero → a = if b then ident else zero := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases b <;> decide

theorem gauged_kernel_scalar (sites : List ι) (S : Space ι) (q : ι) (iso : Isotropic sites S)
    (hz : NullZero sites S q) (add : ∀ u v, S u → S v → S (fun i => plus (u i) (v i)))
    (a : ι → M) (g : Stable S a) (tr0 : ∀ i, tr (a i) = false) :
    (∀ i, a i = zero) ∨ (∀ i, a i = ident) := by
  let b := fun i => shift (a q).1.1 (a i)
  have gb : Stable S b := by
    intro u hu
    have e : applyAt b u = if (a q).1.1 then (fun i => plus (applyAt a u i) (u i))
        else applyAt a u := by
      funext i
      simp only [b,applyAt,shift_action]
      cases (a q).1.1 <;> rfl
    rw [e]
    split
    · exact add _ _ (g u hu) hu
    · exact g u hu
  have zz : (b q).1.1 = false := by
    change ((a q).1.1 ^^ (a q).1.1) = false
    cases (a q).1.1 <;> rfl
  have e := hz b (fun u v hu hv => iso _ _ (gb u hu) hv) zz
    (fun i => (shift_trace (a i) (a q).1.1).trans (tr0 i))
  have s : ∀ i, a i = if (a q).1.1 then ident else zero :=
    fun i => undo_scalar _ _ (e i)
  cases h : (a q).1.1 with
  | false => left; intro i; simpa [h] using s i
  | true => right; intro i; simpa [h] using s i

theorem axes_end [DecidableEq ι] (sites : List ι) (S : Space ι) (q : ι) (iso : Isotropic sites S)
    (hz : NullZero sites S q) (add : ∀ u v, S u → S v → S (fun i => plus (u i) (v i)))
    (once : ∀ i, parity (fun j => decide (j = i)) sites = true)
    (w : ∀ i, Witness S i X ∧ Witness S i Y ∧ Witness S i Z) : ScalarOnly S := by
  intro a g
  apply gauged_kernel_scalar sites S q iso hz add a g
  intro i
  have wk : Weak sites S a := fun u v hu hv => iso _ _ (g u hu) hv
  have l := one_overlap i sites (once i) S a wk
  obtain ⟨x,y,z⟩ := w i
  rcases three_lines (a i) (l X x) (l Z z) (l Y y) with e | e <;> rw [e] <;> rfl

end Binary
