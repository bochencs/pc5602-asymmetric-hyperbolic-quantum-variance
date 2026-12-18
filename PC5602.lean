import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite Fourier cancellation and rigidity of the sheet action. -/
namespace OrbitCover

abbrev Bit := Fin 2
abbrev Block := Bit × Bit
abbrev Main := Fin 4 → Block
abbrev Turn := Fin 3
abbrev Params := Turn × Turn
abbrev Sheet := Turn × Main × Block

def rot (x : Block) : Block := (x.2, x.1 + x.2)

def turn (n : Turn) (x : Block) : Block :=
  if n = 0 then x else if n = 1 then rot x else rot (rot x)

def power (h : Params) (i : Fin 4) : Turn :=
  if i = 0 then h.1 else if i = 1 then h.2 else
  if i = 2 then h.1 + h.2 else h.1 - h.2

def spin (h : Params) (k : Main) : Main := fun i => turn (power h i) (k i)

theorem turn_add : ∀ a b : Turn, ∀ x : Block,
    turn (a + b) x = turn a (turn b x) := by decide

theorem fixed_rot : ∀ x : Block, rot x = x → x = 0 := by decide

theorem match_power : ∀ h g : Params, ∃ i : Fin 4, power h i = power g i := by
  decide

theorem covers_block : ∀ i : Fin 4, ∃ h : Params, power h i = 1 := by decide

theorem agree (k : Main) (h g : Params) :
    ∃ i, spin h k i = spin g k i := by
  obtain ⟨i, hi⟩ := match_power h g
  exact ⟨i, by simp [spin, hi]⟩

def beta : Main := fun _ => (1, 0)
def dot (v x : Block) : Bit := v.1 * x.1 + v.2 * x.2

def sgn (b : Bit) : ℝ := if b = 0 then 1 else -1

theorem sgn_add (a b : Bit) : sgn (a + b) = sgn a * sgn b := by
  have cases : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
    simp [sgn, show (1 : Bit) + 1 = 0 by decide]

def ch (k x : Main) : ℝ := sgn (∑ i, dot (k i) (x i))

theorem dot_add : ∀ a b c : Block, dot a (b + c) = dot a b + dot a c := by decide

theorem ch_add (k x y : Main) : ch k (x + y) = ch k x * ch k y := by
  simp only [ch, Pi.add_apply, dot_add, Finset.sum_add_distrib, sgn_add]

def toggle (i : Fin 4) : Main := fun j => if j = i then (1, 0) else 0

theorem ch_toggle (k : Main) (i : Fin 4) : ch k (toggle i) = sgn (k i).1 := by
  unfold ch
  rw [Finset.sum_eq_single i]
  · simp only [toggle, ite_true, show ∀ a : Block, dot a (1, 0) = a.1 by decide]
  · intro j _ hji
    simp only [toggle, ite_eq_right hji, show ∀ a : Block, dot a 0 = 0 by decide]
  · simp

theorem cancel_pair (k l : Main) (i : Fin 4) (hi : k i = l i) :
    ∑ x : Main, ch beta x * ch k x * ch l x = 0 := by
  let f : Main → ℝ := fun x => ch beta x * ch k x * ch l x
  have hneg (x : Main) : f (x + toggle i) = -f x := by
    simp only [f, ch_add, ch_toggle, hi]
    have hb : sgn (beta i).1 = -1 := by simp [beta, sgn]
    rw [hb]
    by_cases hz : (l i).1 = 0 <;> simp [sgn, hz]
  have he := Equiv.sum_comp (Equiv.addRight (toggle i)) f
  change ∑ x : Main, f (x + toggle i) = ∑ x, f x at he
  simp only [hneg, Finset.sum_neg_distrib] at he
  exact eq_zero_of_neg_eq he

/-- The coefficients may depend arbitrarily on the auxiliary coordinate. -/
def wave (k : Main) (a : Params → ℝ) (x : Main) : ℝ :=
  ∑ h, a h * ch (spin h k) x

theorem cancel_wave (k : Main) (a b : Params → ℝ) :
    ∑ x : Main, ch beta x * wave k a x * wave k b x = 0 := by
  calc
    _ = ∑ x : Main, ∑ h : Params, ∑ g : Params,
        a h * b g * (ch beta x * ch (spin h k) x * ch (spin g k) x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [wave, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro h _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro g _
      obtain ⟨i, hi⟩ := agree k h g
      rw [← Finset.mul_sum, cancel_pair _ _ i hi, mul_zero]

def weight (p : Sheet) : ℝ := if p.1 = 0 then ch beta p.2.1 else 0

theorem zero_diagonal (f : Sheet → ℝ) (k : Main) (a : Block → Params → ℝ)
    (hf : ∀ x y, f (0, x, y) = wave k (a y) x) :
    ∑ p : Sheet, weight p * (f p)^2 = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = 0
  · subst i
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    simpa only [weight, ite_true, hf, pow_two, mul_assoc] using cancel_wave k (a y) (a y)
  · simp [weight, h]

def move (b : Main) (p : Sheet) : Sheet := (p.1, p.2.1 + b, p.2.2)
def shift (i : Turn) (b : Block) (p : Sheet) : Sheet :=
  (p.1, p.2.1, if p.1 = i then p.2.2 + b else p.2.2)
def twist (h : Params) (p : Sheet) : Sheet :=
  (p.1, spin h p.2.1, turn h.1 p.2.2)

theorem fixed_all (x : Main) (h : ∀ t, spin t x = x) : x = 0 := by
  funext i
  obtain ⟨t, ht⟩ := covers_block i
  have he := congrFun (h t) i
  simp only [spin, ht] at he
  exact fixed_rot _ he

theorem rigid (f : Sheet → Sheet)
    (hm : ∀ b p, f (move b p) = move b (f p))
    (hs : ∀ i b p, f (shift i b p) = shift i b (f p))
    (ht : ∀ t p, f (twist t p) = twist t (f p)) :
    ∀ p : Sheet, f p = p := by
  rintro ⟨i, x, y⟩
  have anchor : f (i, 0, 0) = (i, 0, 0) := by
    obtain ⟨j, z, w, hw⟩ : ∃ j z w, f (i, 0, 0) = (j, z, w) :=
      ⟨_, _, _, rfl⟩
    have hij : i = j := by
      by_contra h
      have he := hs j (1, 0) (i, 0, 0)
      simp only [shift, ite_eq_right h, hw, ite_true] at he
      have ne : ∀ b : Block, b ≠ b + (1, 0) := by decide
      exact ne w (congrArg (fun p : Sheet => p.2.2) he)
    have ht0 (t : Params) : spin t z = z ∧ turn t.1 w = w := by
      have he := ht t (i, 0, 0)
      have tz : ∀ n : Turn, turn n 0 = 0 := by decide
      have sz : spin t 0 = 0 := by funext k; exact tz _
      simp only [twist, sz, tz, hw] at he
      exact ⟨congrArg (fun p : Sheet => p.2.1) he.symm,
        congrArg (fun p : Sheet => p.2.2) he.symm⟩
    rw [hw, fixed_all z (fun t => (ht0 t).1), fixed_rot w (ht0 (1, 0)).2, hij]
  have gen : (i, x, y) = move x (shift i y (i, 0, 0)) := by simp [move, shift]
  rw [gen, hm, hs, anchor]

def cycle (p : Sheet) : Sheet :=
  (p.1 + 1, fun i => rot (p.2.1 i), p.2.2)

/-- Four times the entries of the parallel averaging and shift operator. -/
def entry (p q : Sheet) : ℝ :=
  if p.1 = q.1 + 1 ∧ p.2.1 = q.2.1 then 1 else 0

theorem forward_trace :
    ∑ p : Sheet, weight p * entry p (cycle p) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have ne : ∀ i : Turn, i ≠ i + 1 + 1 := by decide
  simp [entry, cycle, ne]

theorem cycle_fixed (x : Main) :
    (fun i => rot (x i)) = x ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact fixed_rot _ (congrFun h i)
  · rintro rfl
    rfl

theorem backward_trace :
    ∑ q : Sheet, weight (cycle q) * entry (cycle q) q = 4 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (2 : Turn)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Main)]
    · have val : ch beta 0 = 1 := by
        have hz : ∀ a : Block, dot a 0 = 0 := by decide
        simp [ch, hz, sgn]
      have two : (2 : Turn) + 1 = 0 := by decide
      have card : Fintype.card Block = 4 := by decide
      change ∑ _ : Block, (if (2 : Turn) + 1 = 0 then ch beta 0 else 0) *
        (if (2 : Turn) + 1 = 2 + 1 ∧ (0 : Main) = 0 then (1 : ℝ) else 0) = 4
      simp [two, val, card]
    · intro x _ hx
      simp [entry, cycle, cycle_fixed, hx]
    · simp
  · intro i _ hi
    have ne : ∀ j : Turn, j ≠ 2 → j + 1 ≠ 0 := by decide
    simp [weight, cycle, ne i hi]
  · simp

#print axioms turn_add
#print axioms zero_diagonal
#print axioms rigid
#print axioms forward_trace
#print axioms backward_trace

end OrbitCover
