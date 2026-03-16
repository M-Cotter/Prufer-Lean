import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Int.Basic

-- Mathlib.RingTheory.Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
-- Mathlib.Analysis.SpecialFunctions.Complex.Log

def Prufer (p : ℕ) := {z : ℂ // (∃ n, z ^ (p ^ n) = 1) ∧ z ≠ 0}

namespace Prufer

noncomputable section

variable {n : ℕ} (nneo : n ≠ 0)

private def mul : Prufer n → Prufer n → Prufer n :=
  fun x y ↦ ⟨x.1 * y.1, by
  rcases x.2.1 with ⟨xn, hxn⟩
  rcases y.2.1 with ⟨yn, hyn⟩
  constructor
  · use xn + yn
    rw [pow_add, mul_pow, pow_mul, hxn,
      mul_comm (n ^ xn), pow_mul, hyn,
      one_pow, one_pow, one_mul]
  · apply mul_ne_zero_iff.mpr
    exact ⟨x.2.2, y.2.2⟩
  ⟩

private def one : Prufer n :=
  ⟨1, ⟨0, by rw [one_pow]⟩, Ne.symm (zero_ne_one' ℂ)⟩

private def inv : Prufer n → Prufer n :=
  fun (x : Prufer n) ↦ ⟨x.1⁻¹, by
  rcases x.2.1 with ⟨xn, hxn⟩
  constructor
  · use xn
    rw [inv_pow, hxn, inv_one]
  · exact inv_ne_zero x.2.2
  ⟩

instance : Inhabited (Prufer n) where
  default := (@one n)

@[simp]
theorem coe_mul1 (a b : Prufer n) :
  (mul a b : Prufer n).1 = a.1 * b.1 := rfl

@[simp]
theorem coe_one1 :
  (@one n : Prufer n).1 = (1 : ℂ) := rfl

@[simp]
theorem coe_inv1 (x : Prufer n) :
  (inv x : Prufer n).1 = x.1⁻¹ := rfl

theorem Prufer_one_mul : ∀ (x : Prufer n), mul (@one n) x = x := by
  intro x
  apply Subtype.ext
  rw [coe_mul1, coe_one1, one_mul]

theorem Prufer_mul_one : ∀ (x : Prufer n), mul x (@one n) = x := by
  intro x
  apply Subtype.ext
  rw [coe_mul1, coe_one1, mul_one]

theorem Prufer_inv_mul_cancel : ∀ (x : Prufer n), mul (inv x) x = (@one n) := by
  intro x
  apply Subtype.ext
  rw [coe_mul1, coe_inv1, inv_mul_cancel₀ (x.2.2), coe_one1]

theorem Prufer_mul_comm : ∀ (x y : Prufer n), mul x y = mul y x := by
  intro x y
  apply Subtype.ext
  rw [coe_mul1, coe_mul1, mul_comm]

instance : Group (Prufer n) where
  mul := mul
  mul_assoc := by
    intro a b c
    apply Subtype.ext
    simp only [(· * ·), HMul.hMul, coe_mul1]
    rw [Mul.mul_eq_hMul, mul_assoc]
  one := one
  one_mul := Prufer_one_mul
  mul_one := Prufer_mul_one
  inv := inv
  inv_mul_cancel := Prufer_inv_mul_cancel


@[simp] theorem coe_mul (a b : Prufer n) :
  (a * b : Prufer n).1 = a.1 * b.1 := rfl

@[simp] theorem coe_one :
  (1 : Prufer n).1 = (1 : ℂ) := rfl

@[simp] theorem coe_inv (x : Prufer n) :
  (x⁻¹ : Prufer n).1 = x.1⁻¹ := rfl

@[simp] theorem coe_pow (x : Prufer n) (m : Nat) :
  x.1 ^ m = (x ^ m).1 := by
  induction m with
  | zero => simp only [pow_zero, coe_one]
  | succ k hk => rw [pow_add, pow_add, hk, coe_mul, pow_one, pow_one]

@[simp] theorem orderOf_coe (x : Prufer n) : orderOf x.1 = orderOf x := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [Subtype.ext_iff]
  simp only [ne_eq, coe_pow, coe_one]

instance : CommGroup (Prufer n) where
  mul_comm := Prufer_mul_comm

#check ZMod.val_mul

theorem prufer_fin_order (x : Prufer p) (ppos : 0 < p) : IsOfFinOrder x := by
  rcases x.2.1 with ⟨xn, hxn⟩
  apply isOfFinOrder_iff_pow_eq_one.mpr
  use p ^ xn
  constructor
  · apply Nat.pow_pos ppos
  · apply Subtype.ext
    rw [← coe_pow, hxn, coe_one]

theorem prufer_dvd_order {p : ℕ} (pprime : Nat.Prime p) (x : Prufer p) (xneone : x ≠ 1) :
    p ∣ orderOf x := by
  rcases x.2.1 with ⟨xn, hxn⟩
  have : orderOf x ∣ (p ^ xn) := by
    rw [coe_pow] at hxn
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subtype.ext
    rw [hxn, coe_one]
  apply (Nat.dvd_prime_pow pprime).mp at this
  rcases this with ⟨y, oy, hy⟩
  rw [hy]
  apply Nat.div_pow_of_pos
  revert hy
  contrapose!
  intro hy
  have : y = 0 := Nat.eq_zero_of_le_zero hy
  rw [this, pow_zero]
  intro orderx
  apply orderOf_eq_one_iff.mp at orderx
  contradiction

theorem prufer_order_ppow {p : ℕ} (pprime : Nat.Prime p) (x : Prufer p) :
    ∃ k : ℕ, orderOf x = p ^ k := by
  rcases x.2.1 with ⟨xn, hxn⟩
  have : orderOf x ∣ (p ^ xn) := by
    rw [coe_pow] at hxn
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subtype.ext
    rw [hxn, coe_one]
  apply (Nat.dvd_prime_pow pprime).mp at this
  rcases this with ⟨y, hy⟩
  use y
  exact hy.2

theorem prufer_primitive_root {p : ℕ} (pprime : Nat.Prime p) (x : Prufer p) :
    ∃ k : ℕ, IsPrimitiveRoot x.1 (p ^ k) := by
  rcases (prufer_order_ppow pprime x) with ⟨j, hj⟩
  use j
  rw [← hj, ← orderOf_coe]
  exact IsPrimitiveRoot.orderOf _

theorem aux {p : ℕ} (pprime : Nat.Prime p) (x y : Prufer p) :
  orderOf x = orderOf y → ∃ k : ℕ, y ^ k = x := by
  intro xyorder
  sorry

theorem prufer_order_dvd {p : ℕ} (pprime : Nat.Prime p) (x y : Prufer p) :
  orderOf x ≤ orderOf y → ∃ k : ℕ, y ^ k = x := by
  intro hxy
  rcases (prufer_order_ppow pprime x) with ⟨xn, hxn⟩
  rcases (prufer_order_ppow pprime y) with ⟨yn, hyn⟩
  have xnleyn : xn ≤ yn := by
    rw [hxn, hyn] at hxy
    apply (Nat.pow_le_pow_iff_right (Nat.Prime.one_lt pprime)).mp
    exact hxy
  have : orderOf x ∣ orderOf y := by
    rw [hxn, hyn]
    apply pow_dvd_pow _ xnleyn
  rcases this with ⟨j, hj⟩
  have : orderOf (y ^ j) = orderOf x := by
    rw [orderOf_pow']
    · rw [hyn, hxn] at hj
      have : j = p ^ (yn - xn) := by
        sorry
      rw [hyn, this, hxn, Nat.gcd_eq_right_iff_dvd.mpr (pow_dvd_pow _ (Nat.sub_le yn xn))]
      rw [Nat.pow_div, Nat.sub_sub_eq_min, min_eq_right_iff.mpr xnleyn]
      · exact Nat.sub_le yn xn
      · exact Nat.Prime.pos pprime
    intro j_zero
    rw [j_zero, mul_zero, orderOf_eq_zero_iff] at hj
    apply hj (prufer_fin_order y (Nat.Prime.pos pprime))
  rcases aux pprime x (y ^ j) this.symm with ⟨a, ha⟩
  use j * a
  rwa [pow_mul]

theorem prufer_finite_subgroup_cyclic (H : Subgroup (Prufer n)) [Fintype H] :
    IsCyclic H := by
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  sorry

def hom1 {a b : ℕ} :
    Prufer a × Prufer b →* Prufer (a * b) := {
      toFun := fun ⟨x, y⟩ ↦ ⟨x.1 * y.1, by
      rcases x.2.1 with ⟨xn, hxn⟩
      rcases y.2.1 with ⟨yn, hyn⟩
      constructor
      · use xn + yn
        rw [pow_add, mul_pow, mul_pow, pow_mul, pow_mul, hxn, one_pow, one_pow,
          one_mul, mul_comm, pow_mul, mul_comm, mul_pow, pow_mul, pow_mul, hyn,
          one_pow, one_pow, one_pow]
      · apply mul_ne_zero_iff.mpr
        exact ⟨x.2.2, y.2.2⟩
      ⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        simp
        ring
    }

def iso1 {a b : ℕ} (abCoprime : Nat.Coprime a b) :
    Prufer a × Prufer b ≃* Prufer (a * b) := by
  apply MulEquiv.ofBijective hom1
  constructor
  · intro x y hxy
    unfold hom1 at hxy
    dsimp at hxy
    have prod_eq : x.1.1 * x.2.1 = y.1.1 * y.2.1 := by sorry
    have : x.1.1 = y.1.1 := by sorry
    ext
    · apply Subtype.ext this
    · rw [this] at prod_eq
      apply mul_eq_mul_left_iff.mp at prod_eq
      apply (or_iff_left (y.1.2.2)).mp at prod_eq
      exact Subtype.ext prod_eq
  · sorry

end

end Prufer
