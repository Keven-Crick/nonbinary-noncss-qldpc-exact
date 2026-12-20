import Init

namespace Signed
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
abbrev Lag := Int × Int × Int
abbrev Term := Lag × Int
abbrev Entry := Nat × Lag × Int × Int
abbrev Row := List Entry
inductive Orbit where | a | b | c

def diff (u v : Lag) : Lag := (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def cross (u v : Entry) : Int := u.2.2.1*v.2.2.2 - u.2.2.2*v.2.2.1

def edges (r s : Row) : List Term := r.flatMap fun u => s.filterMap fun v =>
  if u.1 = v.1 ∧ cross u v ≠ 0 then some (diff u.2.1 v.2.1, cross u v) else none

def value (f : Lag → Bool) (e : Term) : Int := if f e.1 then e.2 else 0
def tally (f : Lag → Bool) : List Term → Int
  | [] => 0
  | e::es => value f e + tally f es

def opposite (e : Term) : Term := (e.1,-e.2)

def pushTerm (e : Term) : List Term → List Term
  | [] => [e]
  | a::as' => if a = opposite e then as' else a :: pushTerm e as'

def reduceTerms : List Term → List Term
  | [] => []
  | e::es => pushTerm e (reduceTerms es)

theorem cancel_value (f : Lag → Bool) (e : Term) : value f (opposite e) = -value f e := by
  unfold value opposite
  change (if f e.1 then -e.2 else 0) = -(if f e.1 then e.2 else 0)
  cases f e.1 <;> simp

theorem push_value (f : Lag → Bool) (e : Term) (es : List Term) :
    tally f (pushTerm e es) = value f e + tally f es := by
  induction es with
  | nil => rfl
  | cons a xs ih =>
    rw [pushTerm]
    by_cases h : a = opposite e
    · rw [if_pos h, h, tally, cancel_value]; omega
    · rw [if_neg h, tally, ih, tally]; omega

theorem reduction_sound (f : Lag → Bool) (es : List Term) :
    tally f (reduceTerms es) = tally f es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [reduceTerms, push_value, ih, tally]

-- Column, shift coefficients, signed x and z. Entries are not binary labels.
def six : Orbit → Row
  | .a => [(0,(0,0,0),1,1),(1,(0,0,0),1,0),(2,(0,0,0),0,-1),
           (3,(0,0,0),1,0),(0,(2,0,0),0,-1),(2,(2,0,0),1,0)]
  | .b => [(2,(0,0,0),1,-1),(3,(0,0,0),1,-1),(1,(0,1,0),1,-1),
           (0,(2,1,0),1,0),(2,(-2,0,0),1,0),(0,(4,1,0),1,1)]
  | .c => [(0,(0,0,0),0,1),(3,(0,0,0),1,-1),(2,(-4,-1,0),0,-1),
           (3,(-3,-1,0),1,0),(1,(-3,0,0),-1,0),(1,(-6,-1,0),-1,1)]

def eight : Orbit → Row
  | .a => [(0,(0,0,0),0,1),(1,(0,0,0),0,-1),(2,(0,0,0),1,-1),(3,(0,0,0),1,1),
           (1,(1,0,0),1,0),(1,(0,1,0),1,0),(0,(0,-1,0),-1,-1),(0,(-1,0,0),-1,-1)]
  | .b => [(0,(0,0,0),0,1),(3,(1,0,1),1,1),(1,(1,1,0),-1,1),(3,(1,1,0),0,1),
           (3,(1,-1,2),0,1),(2,(0,0,2),0,1),(1,(1,0,2),1,-1),(2,(1,0,2),0,-1)]
  | .c => [(0,(0,0,0),1,0),(3,(0,0,0),-1,0),(3,(1,0,0),1,0),(2,(0,1,0),-1,0),
           (0,(0,-1,2),-1,0),(2,(0,-1,2),-1,0),(2,(0,0,1),-1,1),(1,(1,0,2),0,1)]

theorem six_balanced (i j : Orbit) : reduceTerms (edges (six i) (six j)) = [] := by
  cases i <;> cases j <;> decide

theorem eight_balanced (i j : Orbit) : reduceTerms (edges (eight i) (eight j)) = [] := by
  cases i <;> cases j <;> decide

def overlap (r s : Row) (f : Lag → Bool) (p : Int) : Int := tally f (edges r s) % p

theorem universal (r s : Row) (f : Lag → Bool) (p : Int)
    (h : reduceTerms (edges r s) = []) : overlap r s f p = 0 := by
  unfold overlap
  rw [← reduction_sound f (edges r s), h, tally]
  simp

theorem six_commutes (i j : Orbit) (f : Lag → Bool) (p : Int) :
    overlap (six i) (six j) f p = 0 := universal _ _ _ _ (six_balanced i j)

theorem eight_commutes (i j : Orbit) (f : Lag → Bool) (p : Int) :
    overlap (eight i) (eight j) f p = 0 := universal _ _ _ _ (eight_balanced i j)

def lagAt (a b c t m : Int) (l : Lag) : Bool :=
  decide ((l.1*a + l.2.1*b + l.2.2*c - t) % m = 0)

theorem cyclic_commutes (i j : Orbit) (a b c t m p : Int) :
    overlap (six i) (six j) (lagAt a b 0 t m) p = 0 ∧
    overlap (eight i) (eight j) (lagAt a b c t m) p = 0 :=
  ⟨six_commutes .., eight_commutes ..⟩

-- Syndrome of Z in column q at offset s; f is an indicator of the check index.
def zSyn (f : Int → Int) (a b s : Int) (q : Nat) : Row → Int
  | [] => 0
  | (c,l,x,_)::r => (if c = q then x * f (s - (l.1*a + l.2.1*b)) else 0) + zSyn f a b s q r

theorem twin (a b : Int) (f : Int → Int) (periodic : ∀ i, f (i+(6*a+b)) = f i)
    (j : Orbit) : zSyn f a b 0 0 (six j) = zSyn f a b (2*a) 2 (six j) := by
  have h (i k : Int) (e : k = i+(6*a+b)) : f i = f k := by rw [e, periodic]
  cases j with
  | a => simp [six,zSyn]
  | b =>
    have e₁ : f (-(2*a+b)) = f (2*a - -2*a) := h _ _ (by omega)
    have e₂ : f (-(4*a+b)) = f (2*a) := h _ _ (by omega)
    simp [six,zSyn] at e₁ e₂ ⊢
    omega
  | c => simp [six,zSyn]

theorem resonant_zero (a b : Int) (f : Int → Int) (periodic : ∀ i, f (i+(6*a+b)) = f i)
    (j : Orbit) (p : Int) :
    (zSyn f a b 0 0 (six j) - zSyn f a b (2*a) 2 (six j)) % p = 0 := by
  rw [twin a b f periodic j]
  simp
end Signed
