import Init

namespace Signed
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

-- A small bounded quantifier, with a transparent proof of coverage.
def every : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && every n (fun i => f i.succ)

theorem every_spec {n : Nat} (f : Fin n → Bool) (h : every n f = true) :
    ∀ i, f i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    intro i
    exact Fin.cases (motive := fun i => f i = true) h.1 (ih (fun j => f j.succ) h.2) i

abbrev Site (p : Nat) := Fin p × Fin p
variable {p : Nat} [NeZero p]

def origin (p : Nat) [NeZero p] : Site p := (0,0)
def addV (u v : Site p) : Site p := (u.1+v.1,u.2+v.2)
def subV (u v : Site p) : Site p := (u.1-v.1,u.2-v.2)
def scaleV (a : Fin p) (v : Site p) : Site p := (a*v.1,a*v.2)
def form (u v : Site p) : Fin p := u.1*v.2 - u.2*v.1
def reflZ (v : Site p) : Site p := (v.1,0-v.2)

def basic (p : Nat) [NeZero p] := every p fun a => every p fun b =>
  decide (0-(a+b) = (0-a)+(0-b)) && decide (0-(a*b) = a*(0-b)) &&
  decide (0-(0-a)=a) && decide (a-0=a) &&
  decide (form (a,b) (0,1) = a) && decide (form (1,0) (a,b) = b)

def skewCheck (p : Nat) [NeZero p] := every p fun a => every p fun b =>
  every p fun c => every p fun d =>
  decide (form (reflZ (a,b)) (c,d) + form (a,b) (reflZ (c,d)) = 0)

structure Laws (p : Nat) [NeZero p] : Prop where
  basics : basic p = true
  skew : skewCheck p = true
  odd : (1 : Fin p) + 1 ≠ 0
  unit : (1 : Fin p) ≠ 0

theorem laws3 : Laws 3 := by constructor <;> decide
theorem laws5 : Laws 5 := by constructor <;> decide

theorem identities (l : Laws p) (a b : Fin p) :
    (0-(a+b) = (0-a)+(0-b)) ∧ (0-(a*b) = a*(0-b)) ∧
    (0-(0-a)=a) ∧ (a-0=a) ∧
    form (a,b) (0,1) = a ∧ form (1,0) (a,b) = b := by
  have t := l.basics
  unfold basic at t
  have h := every_spec _ (every_spec _ t a) b
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem reflection_skew (l : Laws p) (u v : Site p) :
    form (reflZ u) v + form u (reflZ v) = 0 := by
  have t := l.skew
  unfold skewCheck at t
  exact of_decide_eq_true (every_spec _ (every_spec _ (every_spec _
    (every_spec _ t u.1) u.2) v.1) v.2)

structure Lin (p : Nat) [NeZero p] where
  act : Site p → Site p
  plus : ∀ u v, act (addV u v) = addV (act u) (act v)
  times : ∀ a v, act (scaleV a v) = scaleV a (act v)

def compose (f g : Lin p) : Lin p where
  act u := f.act (g.act u)
  plus u v := by rw [g.plus, f.plus]
  times a v := by rw [g.times, f.times]

def mirror (l : Laws p) : Lin p where
  act := reflZ
  plus u v := Prod.ext rfl (identities l u.2 v.2).1
  times a v := Prod.ext rfl (identities l a v.2).2.1

-- Sp in its form-preserving definition, with the linear inverse supplied.
structure Frame (p : Nat) [NeZero p] where
  f : Lin p
  g : Lin p
  fg : ∀ v, f.act (g.act v) = v
  gf : ∀ v, g.act (f.act v) = v
  symp : ∀ u v, form (f.act u) (f.act v) = form u v

def traceV (M : Lin p) : Fin p := (M.act (1,0)).1 + (M.act (0,1)).2

theorem identity_not_traceless (l : Laws p) : (1 : Fin p) + 1 ≠ 0 := l.odd

theorem inverse_symp (L : Frame p) (u v : Site p) :
    form (L.g.act u) (L.g.act v) = form u v := by
  rw [← L.symp, L.fg, L.fg]

def pull (l : Laws p) (L : Frame p) := compose L.g (compose (mirror l) L.f)

theorem pull_action (l : Laws p) (L : Frame p) (v : Site p) :
    L.f.act ((pull l L).act v) = reflZ (L.f.act v) := L.fg _

theorem pull_involution (l : Laws p) (L : Frame p) (v : Site p) :
    (pull l L).act ((pull l L).act v) = v := by
  have h : ∀ u : Site p, reflZ (reflZ u) = u := fun u =>
    Prod.ext rfl (identities l u.2 0).2.2.1
  change L.g.act (reflZ (L.f.act ((pull l L).act v))) = v
  rw [pull_action, h, L.gf]

theorem pull_traceless (l : Laws p) (L : Frame p) : traceV (pull l L) = 0 := by
  let M := pull l L
  have h (u v : Site p) : form (M.act u) v + form u (M.act v) = 0 := by
    change form ((pull l L).act u) v + form u ((pull l L).act v) = 0
    rw [← L.symp ((pull l L).act u) v, ← L.symp u ((pull l L).act v),
        pull_action, pull_action, reflection_skew l]
  have t := h (1,0) (0,1)
  have e (x : Site p) : form x (0,1) = x.1 ∧ form (1,0) x = x.2 :=
    (identities l x.1 x.2).2.2.2.2
  rw [(e _).1, (e _).2] at t
  exact t

abbrev Word (p n : Nat) := Fin n → Site p
variable {n : Nat}

def total (s : List (Fin n)) (v w : Word p n) : Fin p :=
  s.foldr (fun i r => form (v i) (w i) + r) 0

def transform (L : Fin n → Lin p) (v : Word p n) : Word p n := fun i => (L i).act (v i)
def rotate (L : Fin n → Frame p) := transform (fun i => (L i).f)

theorem total_invariant (L : Fin n → Frame p) (s : List (Fin n)) (v w : Word p n) :
    total s (rotate L v) (rotate L w) = total s v w := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change form ((L i).f.act (v i)) ((L i).f.act (w i)) + total s (rotate L v) (rotate L w) =
      form (v i) (w i) + total s v w
    rw [(L i).symp, ih]

theorem commutes_iff (L : Fin n → Frame p) (s : List (Fin n)) (v w : Word p n) :
    total s (rotate L v) (rotate L w) = 0 ↔ total s v w = 0 := by rw [total_invariant]

-- CSS in the L frame: split words belong, and subtraction is closed there.
def CSS (S : Word p n → Prop) (L : Fin n → Frame p) : Prop :=
  let T := fun w : Word p n => S (transform (fun i => (L i).g) w)
  (∀ w, T w → T (fun i => ((w i).1,0)) ∧ T (fun i => (0,(w i).2))) ∧
  (∀ u v, T u → T v → T (fun i => subV (u i) (v i)))

def Rigid (S : Word p n → Prop) : Prop :=
  ∀ M : Fin n → Lin p, (∀ i, traceV (M i) = 0) → (∀ v, S v → S (transform M v)) →
    ∀ i u, (M i).act u = origin p

theorem css_preserves (l : Laws p) (S : Word p n → Prop) (L : Fin n → Frame p)
    (c : CSS S L) (v : Word p n) (hv : S v) :
    S (transform (fun i => pull l (L i)) v) := by
  let w := rotate L v
  have inv : transform (fun i => (L i).g) w = v := funext fun i => (L i).gf _
  have hw : S (transform (fun i => (L i).g) w) := by rw [inv]; exact hv
  have split := c.1 w hw
  have h := c.2 (fun i => ((w i).1,0)) (fun i => (0,(w i).2)) split.1 split.2
  have E : (fun i => subV ((w i).1,0) (0,(w i).2)) = (fun i => reflZ (w i)) :=
    funext fun i => Prod.ext (identities l (w i).1 0).2.2.2.1 rfl
  rw [E] at h
  exact h

theorem no_lc_css (l : Laws p) (S : Word p (n+1) → Prop) (r : Rigid S)
    (L : Fin (n+1) → Frame p) : ¬ CSS S L := by
  intro c
  have z := r (fun i => pull l (L i)) (fun i => pull_traceless l (L i))
    (css_preserves l S L c) 0
  have h := pull_involution l (L 0) (1,0)
  rw [z] at h
  exact l.unit (congrArg Prod.fst h.symm)

theorem no_lc_css3 (S : Word 3 (n+1) → Prop) (r : Rigid S) (L : Fin (n+1) → Frame 3) :
    ¬ CSS S L := no_lc_css laws3 S r L

theorem no_lc_css5 (S : Word 5 (n+1) → Prop) (r : Rigid S) (L : Fin (n+1) → Frame 5) :
    ¬ CSS S L := no_lc_css laws5 S r L
end Signed
