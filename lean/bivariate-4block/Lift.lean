import LocalFrame
namespace Binary
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

-- A lag is a linear form in three freely chosen group elements.
abbrev Lag := Int × Int × Int
abbrev Edge := Nat × P × Lag
abbrev Row := List Edge
inductive Kind where | a | b | c

def short : Kind → Row
  | .a => [(0,Y,0,0,0),(1,X,0,0,0),(2,Z,0,0,0),(3,X,0,0,0),(0,Z,2,0,0),(2,X,2,0,0)]
  | .b => [(2,Y,0,0,0),(3,Y,0,0,0),(1,Y,0,1,0),(0,X,2,1,0),(2,X,-2,0,0),(0,Y,4,1,0)]
  | .c => [(0,Z,0,0,0),(3,Y,0,0,0),(2,Z,-4,-1,0),(3,X,-3,-1,0),(1,X,-3,0,0),(1,Y,-6,-1,0)]

def wide : Kind → Row
  | .a => [(0,Z,0,0,0),(1,Z,0,0,0),(2,Y,0,0,0),(3,Y,0,0,0),
           (1,X,1,0,0),(1,X,0,1,0),(0,Y,0,-1,0),(0,Y,-1,0,0)]
  | .b => [(0,Z,0,0,0),(3,Y,1,0,1),(1,Y,1,1,0),(3,Z,1,1,0),
           (3,Z,1,-1,2),(2,Z,0,0,2),(1,Y,1,0,2),(2,Z,1,0,2)]
  | .c => [(0,X,0,0,0),(3,X,0,0,0),(3,X,1,0,0),(2,X,0,1,0),
           (0,X,0,-1,2),(2,X,0,-1,2),(2,Y,0,0,1),(1,Z,1,0,2)]

def diff (u v : Lag) : Lag := (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def lags (u v : Row) : List Lag := u.flatMap fun i => v.filterMap fun j =>
  if i.1 == j.1 && sp i.2.1 j.2.1 then some (diff i.2.2 j.2.2) else none

def toggle (x : Lag) : List Lag → List Lag
  | [] => [x]
  | y::ys => if x = y then ys else y :: toggle x ys

def oddLags : List Lag → List Lag
  | [] => []
  | x::xs => toggle x (oddLags xs)

theorem xor_cancel (a b : Bool) : b = (a ^^ (a ^^ b)) := by cases a <;> cases b <;> rfl

theorem xor_swap (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem toggle_ok (h : Lag → Bool) (x : Lag) (xs : List Lag) :
    parity h (toggle x xs) = (h x ^^ parity h xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [toggle]
    by_cases eq : x = y
    · subst y
      rw [if_pos rfl,parity]
      exact xor_cancel _ _
    · rw [if_neg eq,parity,ih,parity]
      exact xor_swap _ _ _

theorem normalize_lags (h : Lag → Bool) (xs : List Lag) : parity h (oddLags xs) = parity h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [oddLags,toggle_ok,ih,parity]

theorem pair_short (i j : Kind) : oddLags (lags (short i) (short j)) = [] := by
  cases i <;> cases j <;> decide

theorem pair_wide (i j : Kind) : oddLags (lags (wide i) (wide j)) = [] := by
  cases i <;> cases j <;> decide

-- h selects relative displacements; may identify arbitrarily many lags.
theorem lift_short (i j : Kind) (h : Lag → Bool) : parity h (lags (short i) (short j)) = false := by
  exact (normalize_lags h _).symm.trans (congrArg (parity h) (pair_short i j))

theorem lift_wide (i j : Kind) (h : Lag → Bool) : parity h (lags (wide i) (wide j)) = false := by
  exact (normalize_lags h _).symm.trans (congrArg (parity h) (pair_wide i j))

def hit (m x y z d : Int) (l : Lag) := decide ((l.1*x+l.2.1*y+l.2.2*z-d)%m = 0)

theorem cyclic (i j : Kind) (m x y z d : Int) :
    parity (hit m x y 0 d) (lags (short i) (short j)) = false ∧
    parity (hit m x y z d) (lags (wide i) (wide j)) = false :=
  ⟨lift_short _ _ _, lift_wide _ _ _⟩

def badPair : Row := [(1,X,0,1,0),(3,X,0,0,0)]

theorem collision_lags : lags badPair (short .a) = [] ∧
    lags badPair (short .b) = [(0,0,0),(0,0,0)] ∧
    lags badPair (short .c) = [(6,2,0),(0,0,0)] := by decide

theorem two_fault_collapse (h : Lag → Bool) (eq : h (6,2,0) = h (0,0,0)) (i : Kind) :
    parity h (lags badPair (short i)) = false := by
  obtain ⟨a,b,c⟩ := collision_lags
  cases i with
  | a => exact congrArg (parity h) a
  | b => rw [b,parity,parity,parity]; cases h (0,0,0) <;> rfl
  | c => rw [c,parity,parity,parity,eq]; cases h (0,0,0) <;> rfl

end Binary
