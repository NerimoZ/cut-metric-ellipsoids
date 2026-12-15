import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The global metric comparison in the paper. All sums here are over ordered
   pairs. The factor 2 cancels the paper's unordered-pair convention. -/
namespace MetricBound
open Finset
noncomputable section

lemma roundRow {ι : Type} (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ 1)
    (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a + 1) (s : Finset ι) (k : ℕ) :
    0 ≤ ((k : ℝ) + ∑ i ∈ s, x i - a) * ((k : ℝ) + ∑ i ∈ s, x i - b)
        + ∑ i ∈ s, x i * (1 - x i) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty, add_zero]
    rcases (show k ≤ a ∨ b ≤ k by omega) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h))
        (sub_nonpos.mpr (by exact_mod_cast h.trans hab))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab.trans h))
        (sub_nonneg.mpr (by exact_mod_cast h))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h := add_nonneg (mul_nonneg (sub_nonneg.mpr (hu i)) (ih k))
      (mul_nonneg (hx i) (ih (k+1)))
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith only [h]

variable {n : ℕ} (x : Fin n → Fin n → ℝ)

def row (i : Fin n) : ℝ := ∑ j, x i j
def total : ℝ := ∑ i, row x i
def energy : ℝ := ∑ i, ∑ j, x i j ^ 2
def degrees : ℝ := ∑ i, row x i ^ 2

lemma slack (hx : ∀ i j, 0 ≤ x i j) (hu : ∀ i j, x i j ≤ 1) :
    energy x ≤ total x := by
  unfold energy total row
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith [mul_nonneg (hx i j) (sub_nonneg.mpr (hu i j))]

lemma triangleBound (hx : ∀ i j, 0 ≤ x i j) (sym : ∀ i j, x i j = x j i)
    (tri : ∀ i j k, x i j ≤ x i k + x j k) :
    (n : ℝ) * energy x ≤ 2 * degrees x := by
  have one (i j : Fin n) : (n : ℝ) * x i j ^ 2 ≤
      row x i * x i j + row x j * x j i := by
    have h := sum_le_sum (s := univ) (fun k _ => tri i j k)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib] at h
    rw [← sym i j]
    unfold row
    nlinarith only [mul_le_mul_of_nonneg_right h (hx i j)]
  have all := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => one i j
  have h : (∑ i, ∑ j, row x i * x i j) = degrees x := by
    unfold degrees
    exact sum_congr rfl fun i _ => by rw [← mul_sum, sq]; rfl
  simp only [← mul_sum, sum_add_distrib] at all
  have rev : (∑ _i : Fin n, ∑ j, row x j * x j _i) = degrees x := by
    rw [sum_comm]
    exact h
  unfold energy
  simp only [← mul_sum] at h
  linarith only [all, h, rev]

lemma integralBound (hx : ∀ i j, 0 ≤ x i j) (hu : ∀ i j, x i j ≤ 1)
    (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a + 1) (hn : n = a + b) :
    (n : ℝ) * total x - n * ((a : ℝ) * b) ≤ degrees x + total x - energy x := by
  have h (i : Fin n) : (n : ℝ) * row x i - (a : ℝ) * b ≤
      row x i ^ 2 + row x i - ∑ j, x i j ^ 2 := by
    have r := roundRow (x i) (hx i) (hu i) a b hab hba univ 0
    simp only [Nat.cast_zero, zero_add, mul_sub, mul_one, ← sq, sum_sub_distrib] at r
    have en : (n : ℝ) = (a : ℝ) + b := by exact_mod_cast hn
    unfold row
    rw [en]
    linarith only [r]
  have z := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_sub_distrib, sum_add_distrib] at z
  exact z

/-- Twice the nonconstant part, before the positive scale factor. -/
def objective (p : ℝ) : ℝ :=
  (3 * n - 4 + p) * energy x - 2 * degrees x - 2 * p * total x

theorem sharpBound (hx : ∀ i j, 0 ≤ x i j) (hu : ∀ i j, x i j ≤ 1)
    (sym : ∀ i j, x i j = x j i) (tri : ∀ i j k, x i j ≤ x i k + x j k)
    (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a + 1) (hn : n = a + b)
    (p : ℝ) (hp : (n : ℝ) - 2 < p) (hp' : p < 2 * (n - 2 : ℝ)) :
    objective x p ≤ 2 * (2 * (n - 2 : ℝ) - p) * (a * (b : ℝ)) := by
  have hs := slack x hx hu
  have hh : (2 : ℝ) < n := by linarith
  unfold objective
  rcases le_total (total x) (2 * ((a : ℝ) * b)) with hl | hr
  · linarith only [triangleBound x hx sym tri,
      mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2 * (n - 2 : ℝ) - p),
      mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 2 * (n - 2 : ℝ) + p)]
  · linarith only [integralBound x hx hu a b hab hba hn,
      mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ p + 4 - n),
      mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 3 * n - 6 + p)]

/-- Equality requires the balanced total, the binary second moment, and
    the extremal degree sum. Conversely, these three statistics suffice. -/
theorem equalityStats (hx : ∀ i j, 0 ≤ x i j) (hu : ∀ i j, x i j ≤ 1)
    (sym : ∀ i j, x i j = x j i) (tri : ∀ i j k, x i j ≤ x i k + x j k)
    (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a + 1) (hn : n = a + b)
    (p : ℝ) (hp : (n : ℝ) - 2 < p) (hp' : p < 2 * (n - 2 : ℝ)) :
    objective x p = 2 * (2 * (n - 2 : ℝ) - p) * (a * (b : ℝ)) ↔
    total x = 2 * (a * (b : ℝ)) ∧ energy x = total x ∧
    degrees x = n * (a * (b : ℝ)) := by
  have hs := slack x hx hu
  have hh : (2 : ℝ) < n := by linarith
  unfold objective
  constructor
  · intro eq
    have low := triangleBound x hx sym tri
    have high := integralBound x hx hu a b hab hba hn
    have bal : total x = 2 * (a * (b : ℝ)) := by
      rcases lt_trichotomy (total x) (2 * (a * (b : ℝ))) with h | h | h
      · linarith only [eq, low,
          mul_lt_mul_of_pos_left h (by linarith : 0 < 2 * (n - 2 : ℝ) - p),
          mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 2 * (n - 2 : ℝ) + p)]
      · exact h
      · linarith only [eq, high,
          mul_lt_mul_of_pos_left h (by linarith : 0 < p + 4 - n),
          mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 3 * n - 6 + p)]
    have bin : energy x = total x := by
      apply hs.eq_or_lt.resolve_right
      intro h
      linarith only [eq, low, congrArg (fun z : ℝ => (2 * (n - 2 : ℝ) - p) * z) bal,
        mul_lt_mul_of_pos_left h (by linarith : 0 < 2 * (n - 2 : ℝ) + p)]
    refine ⟨bal, bin, ?_⟩
    rw [bin, bal] at eq
    linarith only [eq]
  · rintro ⟨bal, bin, deg⟩
    rw [bin, bal, deg]
    ring

#print axioms sharpBound
#print axioms equalityStats
end
end MetricBound
