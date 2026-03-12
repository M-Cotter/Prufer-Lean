import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Complex.Basic

def Prufer (p : ℕ) := {z : ℂ // ∃ n, z ^ (p ^ n) = 1}

namespace Prufer

noncomputable section

variable {n : ℕ}

private def mul : Prufer n → Prufer n → Prufer n :=
  fun x y ↦ ⟨x.1 * y.1, by
  rcases x.2 with ⟨xn, hxn⟩
  rcases y.2 with ⟨yn, hyn⟩
  use xn + yn
  rw [pow_add, mul_pow, pow_mul, hxn,
    mul_comm (n ^ xn), pow_mul, hyn,
    one_pow, one_pow, one_mul]⟩

private def one : Prufer n :=
  ⟨1, 0, by rw [one_pow]⟩

private def inv : Prufer n → Prufer n :=
  fun (x : Prufer n) ↦ ⟨x.1⁻¹, by
  rcases x.2 with ⟨xn, hxn⟩
  use xn
  rw [inv_pow, hxn, inv_one]
  ⟩

instance : Inhabited (Prufer n) where
  default := (@one n)

@[simp] theorem coe_mul1 (a b : Prufer n) :
  (mul a b : Prufer n).1 = a.1 * b.1 := rfl

@[simp] theorem coe_one1 :
  (@one n : Prufer n).1 = (1 : ℂ) := rfl

@[simp] theorem coe_inv1 (x : Prufer n) :
  (inv x : Prufer n).1 = x.1⁻¹ := rfl

theorem Prufer_one_mul : ∀ (x : Prufer n), mul (@one n) x = x := by
  intro x
  apply Subtype.ext
  rw [coe_mul1, coe_one1, one_mul]

theorem Prufer_mul_one : ∀ (x : Prufer n), mul x (@one n) = x := by
  intro x
  apply Subtype.ext
  rw [coe_mul1, coe_one1, mul_one]

theorem Prufer_ne_zero (x : Prufer n) : x.1 ≠ 0 := by
  intro hx
  rcases x.2 with ⟨xn, hxn⟩
  rw [hx, zero_pow] at hxn
  apply one_ne_zero hxn.symm
  sorry


theorem Prufer_inv_mul_cancel : ∀ (x : Prufer n), mul (inv x) x = (@one n) := by
  intro x
  apply Subtype.ext
  rw [coe_mul1, coe_inv1, inv_mul_cancel₀ (Prufer_ne_zero x), coe_one1]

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

instance : CommGroup (Prufer n) where
  mul_comm := Prufer_mul_comm

#check ZMod.val_mul

def hom1 {a b : ℕ} :
    Prufer a × Prufer b →* Prufer (a * b) := {
      toFun := fun ⟨x, y⟩ ↦ ⟨x.1 * y.1, by
      rcases x.2 with ⟨xn, hxn⟩
      rcases y.2 with ⟨yn, hyn⟩
      use xn + yn
      rw [pow_add, mul_pow, mul_pow, pow_mul, pow_mul, hxn, one_pow, one_pow,
        one_mul, mul_comm, pow_mul, mul_comm, mul_pow, pow_mul, pow_mul, hyn,
        one_pow, one_pow, one_pow]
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
  intro x y hxy
  ext
  apply Subtype.ext
  sorry
  sorry
  sorry

theorem prufer_fin_order (x : Prufer p) (ppos : 0 < p) : IsOfFinOrder x := by
  rcases x.2 with ⟨xn, hxn⟩
  apply isOfFinOrder_iff_pow_eq_one.mpr
  use p ^ xn
  constructor
  · apply Nat.pow_pos ppos
  · apply Subtype.ext
    rw [← coe_pow, hxn, coe_one]

theorem prufer_dvd_order {p : ℕ} (pprime : Nat.Prime p) (x : Prufer p) (xneone : x ≠ 1) :
    p ∣ orderOf x := by
  rcases x.2 with ⟨xn, hxn⟩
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
  rcases x.2 with ⟨xn, hxn⟩
  have : orderOf x ∣ (p ^ xn) := by
    rw [coe_pow] at hxn
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subtype.ext
    rw [hxn, coe_one]
  apply (Nat.dvd_prime_pow pprime).mp at this
  rcases this with ⟨y, hy⟩
  use y
  exact hy.2

theorem aux {p : ℕ} (pprime : Nat.Prime p) (x y : Prufer p) :
  orderOf x = orderOf y → ∃ k : ℕ, y ^ k = x := by sorry


theorem prufer_order_dvd {p : ℕ} (pprime : Nat.Prime p) (x y : Prufer p) :
  orderOf x ≤ orderOf y → ∃ k : ℕ, y ^ k = x := by
  intro hxy
  rcases (prufer_order_ppow pprime x) with ⟨xn, hxn⟩
  rcases (prufer_order_ppow pprime y) with ⟨yn, hyn⟩
  have : xn ≤ yn := by
    rw [hxn, hyn] at hxy
    sorry
  have : orderOf x ∣ orderOf y := by
    rw [hxn, hyn]
    apply pow_dvd_pow _ this
  rcases this with ⟨a, b⟩
  sorry

theorem prufer_finite_subgroup_cyclic (H : Subgroup (Prufer n)) [Fintype H] :
  IsCyclic H := by sorry

end

end Prufer
