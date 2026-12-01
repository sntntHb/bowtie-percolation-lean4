/-!
# Inhomogeneous Bow-Tie Percolation: Algebraic Manifold, Negative-Parameter
# Balancing Mechanism, Boundary Reductions, Geometric Obstruction, and Torus Duality

Self-contained Lean 4 core formalization (zero external imports, zero `sorry`,
zero `native_decide`, zero custom axioms).
-/

namespace BowtiePercolation

/-! ## 1. Commutative Rings and Ordered Commutative Rings -/

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

class OrderedCRing (R : Type) extends CRing R where
  le : R → R → Prop
  lt : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

local infixl:65 " +ᵣ " => CRing.add
local infixl:65 " -ᵣ " => fun a b => CRing.add a (CRing.neg b)
local infixl:70 " *ᵣ " => CRing.mul
local prefix:75 "-ᵣ" => CRing.neg
local infixl:50 " ≤ᵣ " => OrderedCRing.le
local infixl:50 " <ᵣ " => OrderedCRing.lt

section CRingLemmas
variable {R : Type} [CRing R]

theorem add_zero_r (a : R) : (a +ᵣ CRing.zero) = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem add_right_neg_r (a : R) : (a +ᵣ (-ᵣa)) = CRing.zero := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem mul_one_r (a : R) : (a *ᵣ CRing.one) = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib_r (a b c : R) :
    ((a +ᵣ b) *ᵣ c) = ((a *ᵣ c) +ᵣ (b *ᵣ c)) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem zero_mul_r (a : R) : (CRing.zero *ᵣ a) = CRing.zero := by
  have h1 : ((CRing.zero +ᵣ CRing.zero) *ᵣ a) = (CRing.zero *ᵣ a) := by
    rw [CRing.zero_add]
  rw [right_distrib_r] at h1
  have h3 := congrArg (fun x => x +ᵣ (-ᵣ(CRing.zero *ᵣ a))) h1
  rw [CRing.add_assoc, add_right_neg_r, add_zero_r] at h3
  exact h3

theorem mul_zero_r (a : R) : (a *ᵣ CRing.zero) = CRing.zero := by
  rw [CRing.mul_comm]
  exact zero_mul_r a

theorem neg_eq_of_add_eq_zero (a b : R) (h : (a +ᵣ b) = CRing.zero) : (-ᵣa) = b := by
  have h1 := congrArg (fun x => (-ᵣa) +ᵣ x) h
  rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, add_zero_r] at h1
  exact h1.symm

theorem neg_neg_r (a : R) : (-ᵣ(-ᵣa)) = a := by
  apply neg_eq_of_add_eq_zero
  exact CRing.add_left_neg a

theorem neg_add_r (a b : R) : (-ᵣ(a +ᵣ b)) = ((-ᵣa) +ᵣ (-ᵣb)) := by
  apply neg_eq_of_add_eq_zero
  rw [CRing.add_assoc, ← CRing.add_assoc b (-ᵣa) (-ᵣb)]
  rw [CRing.add_comm b (-ᵣa), CRing.add_assoc (-ᵣa) b (-ᵣb)]
  rw [add_right_neg_r, add_zero_r, add_right_neg_r]

theorem neg_mul_left_r (a b : R) : ((-ᵣa) *ᵣ b) = (-ᵣ(a *ᵣ b)) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib_r, add_right_neg_r, zero_mul_r]

theorem neg_mul_right_r (a b : R) : (a *ᵣ (-ᵣb)) = (-ᵣ(a *ᵣ b)) := by
  rw [CRing.mul_comm, neg_mul_left_r, CRing.mul_comm]

theorem neg_zero_r : (-ᵣ(CRing.zero : R)) = CRing.zero := by
  apply neg_eq_of_add_eq_zero
  exact CRing.zero_add CRing.zero

theorem sub_self_r (a : R) : (a -ᵣ a) = CRing.zero :=
  add_right_neg_r a

theorem sub_eq_zero_iff (a b : R) : (a -ᵣ b) = CRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x +ᵣ b) h
    dsimp only at h1
    rw [CRing.add_assoc, CRing.add_left_neg, add_zero_r, CRing.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact add_right_neg_r a

theorem linear_diff_id (b0 s x x' : R) :
    ((b0 +ᵣ (x' *ᵣ s)) -ᵣ (b0 +ᵣ (x *ᵣ s))) = ((x' -ᵣ x) *ᵣ s) := by
  dsimp only
  rw [neg_add_r, CRing.add_assoc, ← CRing.add_assoc (x' *ᵣ s) (-ᵣb0) (-ᵣ(x *ᵣ s))]
  rw [CRing.add_comm (x' *ᵣ s) (-ᵣb0), CRing.add_assoc (-ᵣb0) (x' *ᵣ s) (-ᵣ(x *ᵣ s))]
  rw [← CRing.add_assoc b0 (-ᵣb0), add_right_neg_r, CRing.zero_add]
  rw [← neg_mul_left_r, ← right_distrib_r]

def ofNatR : Nat → R
  | 0 => CRing.zero
  | 1 => CRing.one
  | n + 2 => (ofNatR (n + 1)) +ᵣ CRing.one

def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => -ᵣ(ofNatR (n + 1))

theorem ofNatR_zero : (ofNatR 0 : R) = CRing.zero := rfl
theorem ofNatR_one : (ofNatR 1 : R) = CRing.one := rfl
theorem ofIntR_zero : (ofIntR 0 : R) = CRing.zero := rfl
theorem ofIntR_one : (ofIntR 1 : R) = CRing.one := rfl

theorem ofNatR_succ (n : Nat) : (ofNatR (n + 1) : R) = (ofNatR n +ᵣ CRing.one) := by
  cases n with
  | zero => exact (CRing.zero_add CRing.one).symm
  | succ k => rfl

theorem ofNatR_add (m n : Nat) :
    (ofNatR (m + n) : R) = (ofNatR m +ᵣ ofNatR n) := by
  induction n with
  | zero => exact (add_zero_r (ofNatR m)).symm
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    rw [h1, ofNatR_succ, ih, ofNatR_succ, CRing.add_assoc]

theorem ofIntR_neg (k : Int) : (ofIntR (-k) : R) = (-ᵣ(ofIntR k)) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero_r.symm
    | succ m => rfl
  | negSucc n =>
    change ofNatR (n + 1) = -ᵣ(-ᵣ(ofNatR (n + 1)))
    exact (neg_neg_r _).symm

theorem ofIntR_sub_nat (m n : Nat) :
    (ofIntR (Int.subNatNat m n) : R) = (ofNatR m -ᵣ ofNatR n) := by
  by_cases h : n ≤ m
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    subst hk
    have heq : Int.subNatNat (n + k) n = Int.ofNat k := by
      rw [Int.subNatNat_eq_coe]
      change ((n + k : Nat) : Int) - (n : Int) = (k : Int)
      omega
    rw [heq]
    change ofNatR k = (ofNatR (n + k) -ᵣ ofNatR n)
    dsimp only
    rw [ofNatR_add, CRing.add_comm (ofNatR n) (ofNatR k), CRing.add_assoc, add_right_neg_r, add_zero_r]
  · have hlt : m < n := Nat.lt_of_not_le h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
    have hk1 : n = m + (k + 1) := by omega
    subst hk1
    have heq : Int.subNatNat m (m + (k + 1)) = Int.negSucc k := by
      rw [Int.subNatNat_eq_coe]
      change (m : Int) - ((m + (k + 1) : Nat) : Int) = Int.negSucc k
      omega
    rw [heq]
    change (-ᵣofNatR (k + 1)) = (ofNatR m -ᵣ ofNatR (m + (k + 1)))
    dsimp only
    have hadd : (ofNatR (m + (k + 1)) : R) = (ofNatR m +ᵣ ofNatR (k + 1)) := ofNatR_add m (k + 1)
    rw [hadd, neg_add_r, ← CRing.add_assoc, add_right_neg_r, CRing.zero_add]

theorem ofIntR_add (a b : Int) : (ofIntR (a + b) : R) = (ofIntR a +ᵣ ofIntR b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = Int.subNatNat m (n + 1) := by
        rw [Int.subNatNat_eq_coe]; rfl
      rw [heq, ofIntR_sub_nat]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = Int.subNatNat n (m + 1) := by
        rw [Int.subNatNat_eq_coe]
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [heq, ofIntR_sub_nat, CRing.add_comm]
      rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -(↑(m + 1) : Int) + -(↑(n + 1) : Int) = -(↑(m + n + 1 + 1) : Int)
        omega
      rw [heq]
      change (-ᵣofNatR (m + n + 2)) = ((-ᵣofNatR (m + 1)) +ᵣ (-ᵣofNatR (n + 1)))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, ofNatR_add, neg_add_r]

theorem ofNatR_mul (m n : Nat) :
    (ofNatR (m * n) : R) = (ofNatR m *ᵣ ofNatR n) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero]
    exact (mul_zero_r (ofNatR m)).symm
  | succ n ih =>
    have h1 : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [h1, ofNatR_add, ih, ofNatR_succ, CRing.left_distrib, mul_one_r]

theorem ofIntR_mul (a b : Int) : (ofIntR (a * b) : R) = (ofIntR a *ᵣ ofIntR b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        change (m : Int) * (-(↑(n + 1) : Int)) = -((m * (n + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [heq, ofIntR_neg]
      change (-ᵣofNatR (m * (n + 1))) = (ofNatR m *ᵣ (-ᵣofNatR (n + 1)))
      rw [ofNatR_mul, neg_mul_right_r]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        change (-(↑(m + 1) : Int)) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [heq, ofIntR_neg]
      change (-ᵣofNatR ((m + 1) * n)) = ((-ᵣofNatR (m + 1)) *ᵣ ofNatR n)
      rw [ofNatR_mul, neg_mul_left_r]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(↑(m + 1) : Int)) * (-(↑(n + 1) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [heq]
      change ofNatR ((m + 1) * (n + 1)) = ((-ᵣofNatR (m + 1)) *ᵣ (-ᵣofNatR (n + 1)))
      rw [ofNatR_mul, neg_mul_left_r, neg_mul_right_r, neg_neg_r]

end CRingLemmas

section OrderedCRingLemmas
variable {R : Type} [OrderedCRing R]

theorem le_of_lt_r {a b : R} (h : a <ᵣ b) : a ≤ᵣ b :=
  (OrderedCRing.lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt_r {a b : R} (h : a <ᵣ b) : ¬ (b ≤ᵣ a) :=
  (OrderedCRing.lt_iff_le_not_le a b).mp h |>.2

theorem lt_of_le_of_lt_r {a b c : R} (h1 : a ≤ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c := by
  rw [OrderedCRing.lt_iff_le_not_le]
  constructor
  · exact OrderedCRing.le_trans a b c h1 (le_of_lt_r h2)
  · intro hca
    exact not_le_of_lt_r h2 (OrderedCRing.le_trans c a b hca h1)

theorem lt_of_lt_of_le_r {a b c : R} (h1 : a <ᵣ b) (h2 : b ≤ᵣ c) : a <ᵣ c := by
  rw [OrderedCRing.lt_iff_le_not_le]
  constructor
  · exact OrderedCRing.le_trans a b c (le_of_lt_r h1) h2
  · intro hca
    exact not_le_of_lt_r h1 (OrderedCRing.le_trans b c a h2 hca)

theorem add_le_add_r {a b c d : R} (hab : a ≤ᵣ b) (hcd : c ≤ᵣ d) : (a +ᵣ c) ≤ᵣ (b +ᵣ d) := by
  have h1 : (c +ᵣ a) ≤ᵣ (c +ᵣ b) := OrderedCRing.add_le_add_left a b c hab
  rw [CRing.add_comm c a, CRing.add_comm c b] at h1
  have h2 : (b +ᵣ c) ≤ᵣ (b +ᵣ d) := OrderedCRing.add_le_add_left c d b hcd
  exact OrderedCRing.le_trans _ _ _ h1 h2

theorem add_lt_add_left_r {a b c : R} (h : a <ᵣ b) : (c +ᵣ a) <ᵣ (c +ᵣ b) := by
  rw [OrderedCRing.lt_iff_le_not_le]
  constructor
  · exact OrderedCRing.add_le_add_left a b c (le_of_lt_r h)
  · intro hcb
    have h1 := OrderedCRing.add_le_add_left (c +ᵣ b) (c +ᵣ a) (-ᵣc) hcb
    rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add,
        ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add] at h1
    exact not_le_of_lt_r h h1

theorem add_lt_add_right_r {a b c : R} (h : a <ᵣ b) : (a +ᵣ c) <ᵣ (b +ᵣ c) := by
  rw [CRing.add_comm a c, CRing.add_comm b c]
  exact add_lt_add_left_r h

theorem sub_nonneg_of_le_r {a b : R} (h : a ≤ᵣ b) : CRing.zero ≤ᵣ (b -ᵣ a) := by
  have h1 := OrderedCRing.add_le_add_left a b (-ᵣa) h
  rw [CRing.add_left_neg, CRing.add_comm] at h1
  exact h1

theorem sub_pos_of_lt_r {a b : R} (h : a <ᵣ b) : CRing.zero <ᵣ (b -ᵣ a) := by
  have h1 := add_lt_add_left_r (c := -ᵣa) h
  rw [CRing.add_left_neg, CRing.add_comm] at h1
  exact h1

theorem le_of_sub_nonneg_r {a b : R} (h : CRing.zero ≤ᵣ (b -ᵣ a)) : a ≤ᵣ b := by
  have h1 := OrderedCRing.add_le_add_left CRing.zero (b -ᵣ a) a h
  dsimp only at h1
  rw [add_zero_r, CRing.add_comm b (-ᵣa), ← CRing.add_assoc, add_right_neg_r, CRing.zero_add] at h1
  exact h1

theorem lt_of_sub_pos_r {a b : R} (h : CRing.zero <ᵣ (b -ᵣ a)) : a <ᵣ b := by
  have h1 := add_lt_add_left_r (c := a) h
  dsimp only at h1
  rw [add_zero_r, CRing.add_comm b (-ᵣa), ← CRing.add_assoc, add_right_neg_r, CRing.zero_add] at h1
  exact h1

theorem nonpos_of_nonneg_neg_r {a : R} (h : CRing.zero ≤ᵣ a) : (-ᵣa) ≤ᵣ CRing.zero := by
  have h1 := OrderedCRing.add_le_add_left CRing.zero a (-ᵣa) h
  rw [add_zero_r, CRing.add_left_neg] at h1
  exact h1

theorem neg_lt_zero_of_pos_r {a : R} (h : CRing.zero <ᵣ a) : (-ᵣa) <ᵣ CRing.zero := by
  have h1 := add_lt_add_left_r (c := -ᵣa) h
  rw [add_zero_r, CRing.add_left_neg] at h1
  exact h1

theorem add_nonpos_r {a b : R} (ha : a ≤ᵣ CRing.zero) (hb : b ≤ᵣ CRing.zero) : (a +ᵣ b) ≤ᵣ CRing.zero := by
  have h := add_le_add_r ha hb
  rw [CRing.zero_add] at h
  exact h

theorem add_neg_of_neg_nonpos_r {a b : R} (ha : a <ᵣ CRing.zero) (hb : b ≤ᵣ CRing.zero) : (a +ᵣ b) <ᵣ CRing.zero := by
  have h1 : (a +ᵣ b) ≤ᵣ (a +ᵣ CRing.zero) := OrderedCRing.add_le_add_left b CRing.zero a hb
  rw [add_zero_r] at h1
  exact lt_of_le_of_lt_r h1 ha

theorem add_neg_of_nonpos_neg_r {a b : R} (ha : a ≤ᵣ CRing.zero) (hb : b <ᵣ CRing.zero) : (a +ᵣ b) <ᵣ CRing.zero := by
  rw [CRing.add_comm]
  exact add_neg_of_neg_nonpos_r hb ha

theorem add_pos_of_nonneg_pos_r {a b : R} (ha : CRing.zero ≤ᵣ a) (hb : CRing.zero <ᵣ b) : CRing.zero <ᵣ (a +ᵣ b) := by
  have h1 := OrderedCRing.add_le_add_left CRing.zero a b ha
  rw [add_zero_r, CRing.add_comm] at h1
  exact lt_of_lt_of_le_r hb h1

theorem mul_lt_mul_of_pos_left_r {a b c : R} (hc : CRing.zero <ᵣ c) (hab : a <ᵣ b) : (c *ᵣ a) <ᵣ (c *ᵣ b) := by
  have hba : CRing.zero <ᵣ (b -ᵣ a) := sub_pos_of_lt_r hab
  have hmul : CRing.zero <ᵣ (c *ᵣ (b -ᵣ a)) := OrderedCRing.mul_pos c (b -ᵣ a) hc hba
  have hid : (c *ᵣ (b -ᵣ a)) = ((c *ᵣ b) -ᵣ (c *ᵣ a)) := by
    rw [CRing.left_distrib, neg_mul_right_r]
  rw [hid] at hmul
  exact lt_of_sub_pos_r hmul

theorem mul_le_mul_of_nonneg_left_r {a b c : R} (hc : CRing.zero ≤ᵣ c) (hab : a ≤ᵣ b) : (c *ᵣ a) ≤ᵣ (c *ᵣ b) := by
  have hba : CRing.zero ≤ᵣ (b -ᵣ a) := sub_nonneg_of_le_r hab
  have hmul : CRing.zero ≤ᵣ (c *ᵣ (b -ᵣ a)) := OrderedCRing.mul_nonneg c (b -ᵣ a) hc hba
  have hid : (c *ᵣ (b -ᵣ a)) = ((c *ᵣ b) -ᵣ (c *ᵣ a)) := by
    rw [CRing.left_distrib, neg_mul_right_r]
  rw [hid] at hmul
  exact le_of_sub_nonneg_r hmul

theorem mul_le_mul_of_nonneg_r {a b c d : R}
    (ha : CRing.zero ≤ᵣ a) (hab : a ≤ᵣ b) (hc : CRing.zero ≤ᵣ c) (hcd : c ≤ᵣ d) :
    (a *ᵣ c) ≤ᵣ (b *ᵣ d) := by
  have h1 : (a *ᵣ c) ≤ᵣ (a *ᵣ d) := mul_le_mul_of_nonneg_left_r ha hcd
  have h2 : (a *ᵣ d) ≤ᵣ (b *ᵣ d) := by
    rw [CRing.mul_comm a d, CRing.mul_comm b d]
    exact mul_le_mul_of_nonneg_left_r (OrderedCRing.le_trans _ _ _ hc hcd) hab
  exact OrderedCRing.le_trans _ _ _ h1 h2

end OrderedCRingLemmas

/-! ## 2. Verified Sparse Horner Polynomial Engine (Structurally Recursive) -/

inductive HPoly where
  | const : Int → HPoly
  | node : Nat → HPoly → HPoly → HPoly
  deriving DecidableEq, Repr

def HPoly.mkNode (x : Nat) (lo hi : HPoly) : HPoly :=
  match hi with
  | .const (Int.ofNat 0) => lo
  | _ => .node x lo hi

def HPoly.neg : HPoly → HPoly
  | .const c => .const (-c)
  | .node x lo hi => .mkNode x (HPoly.neg lo) (HPoly.neg hi)

def HPoly.addConst (a : Int) : HPoly → HPoly
  | .const b => .const (a + b)
  | .node y lo hi => .mkNode y (HPoly.addConst a lo) hi

def HPoly.addNodeAux (x : Nat) (add_lo1 add_hi1 : HPoly → HPoly) (lo1 hi1 : HPoly) : HPoly → HPoly
  | .const b => .mkNode x (add_lo1 (.const b)) hi1
  | .node y lo2 hi2 =>
    if x < y then
      .mkNode x (add_lo1 (.node y lo2 hi2)) hi1
    else if y < x then
      .mkNode y (HPoly.addNodeAux x add_lo1 add_hi1 lo1 hi1 lo2) hi2
    else
      .mkNode x (add_lo1 lo2) (add_hi1 hi2)

def HPoly.add : HPoly → HPoly → HPoly
  | .const a, q => HPoly.addConst a q
  | .node x lo1 hi1, q => HPoly.addNodeAux x (HPoly.add lo1) (HPoly.add hi1) lo1 hi1 q

def HPoly.mulX (x : Nat) : HPoly → HPoly
  | .const (Int.ofNat 0) => .const 0
  | .const c => .node x (.const 0) (.const c)
  | .node y lo hi =>
    if x < y then .node x (.const 0) (.node y lo hi)
    else if y < x then .mkNode y (HPoly.mulX x lo) (HPoly.mulX x hi)
    else .node x (.const 0) (.node y lo hi)

def HPoly.mulConst (a : Int) : HPoly → HPoly
  | .const b => .const (a * b)
  | .node y lo hi => .mkNode y (HPoly.mulConst a lo) (HPoly.mulConst a hi)

def HPoly.mulNodeAux (x : Nat) (mul_lo1 mul_hi1 : HPoly → HPoly) : HPoly → HPoly
  | .const (Int.ofNat 0) => .const 0
  | .const b => .mkNode x (mul_lo1 (.const b)) (mul_hi1 (.const b))
  | .node y lo2 hi2 =>
    if x < y then
      .mkNode x (mul_lo1 (.node y lo2 hi2)) (mul_hi1 (.node y lo2 hi2))
    else if y < x then
      .mkNode y (HPoly.mulNodeAux x mul_lo1 mul_hi1 lo2) (HPoly.mulNodeAux x mul_lo1 mul_hi1 hi2)
    else
      let p0 := mul_lo1 lo2
      let p1 := HPoly.add (mul_lo1 hi2) (mul_hi1 lo2)
      let p2 := mul_hi1 hi2
      HPoly.add p0 (HPoly.mulX x (HPoly.add p1 (HPoly.mulX x p2)))

def HPoly.mul : HPoly → HPoly → HPoly
  | .const (Int.ofNat 0), _ => .const 0
  | .const a, q => HPoly.mulConst a q
  | .node x lo1 hi1, q => HPoly.mulNodeAux x (HPoly.mul lo1) (HPoly.mul hi1) q

def HPoly.sub (p q : HPoly) : HPoly := HPoly.add p (HPoly.neg q)

section HPolySoundness
variable {R : Type} [CRing R]

def HPoly.eval (env : Nat → R) : HPoly → R
  | .const c => ofIntR c
  | .node x lo hi => (HPoly.eval env lo +ᵣ (env x *ᵣ HPoly.eval env hi))

theorem HPoly.eval_mkNode (env : Nat → R) (x : Nat) (lo hi : HPoly) :
    HPoly.eval env (HPoly.mkNode x lo hi) =
      (HPoly.eval env lo +ᵣ (env x *ᵣ HPoly.eval env hi)) := by
  cases hi with
  | const c =>
    cases c with
    | ofNat n =>
      cases n with
      | zero =>
        change HPoly.eval env lo = (HPoly.eval env lo +ᵣ (env x *ᵣ CRing.zero))
        rw [mul_zero_r, add_zero_r]
      | succ _ => rfl
    | negSucc _ => rfl
  | node _ _ _ => rfl

theorem HPoly.eval_neg (env : Nat → R) (p : HPoly) :
    HPoly.eval env (HPoly.neg p) = (-ᵣ(HPoly.eval env p)) := by
  induction p with
  | const c => exact ofIntR_neg c
  | node x lo hi ih1 ih2 =>
    simp only [HPoly.neg, HPoly.eval_mkNode, HPoly.eval]
    rw [ih1, ih2, neg_mul_right_r, neg_add_r]

theorem HPoly.eval_addConst (env : Nat → R) (a : Int) (q : HPoly) :
    HPoly.eval env (HPoly.addConst a q) = (ofIntR a +ᵣ HPoly.eval env q) := by
  induction q with
  | const b => exact ofIntR_add a b
  | node y lo hi ih_lo _ =>
    simp only [HPoly.addConst, HPoly.eval_mkNode, HPoly.eval]
    rw [ih_lo, CRing.add_assoc]

theorem HPoly.eval_addNodeAux (env : Nat → R) (x : Nat) (lo1 hi1 : HPoly)
    (add_lo1 add_hi1 : HPoly → HPoly)
    (h_lo : ∀ q, HPoly.eval env (add_lo1 q) = (HPoly.eval env lo1 +ᵣ HPoly.eval env q))
    (h_hi : ∀ q, HPoly.eval env (add_hi1 q) = (HPoly.eval env hi1 +ᵣ HPoly.eval env q))
    (q : HPoly) :
    HPoly.eval env (HPoly.addNodeAux x add_lo1 add_hi1 lo1 hi1 q) =
      ((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) +ᵣ HPoly.eval env q) := by
  induction q with
  | const b =>
    simp only [HPoly.addNodeAux, HPoly.eval_mkNode, h_lo, HPoly.eval]
    rw [CRing.add_assoc, CRing.add_comm (ofIntR b) (env x *ᵣ HPoly.eval env hi1), ← CRing.add_assoc]
  | node y lo2 hi2 ih_lo2 _ =>
    simp only [HPoly.addNodeAux]
    split
    · rw [HPoly.eval_mkNode, h_lo]
      change ((HPoly.eval env lo1 +ᵣ HPoly.eval env (.node y lo2 hi2)) +ᵣ (env x *ᵣ HPoly.eval env hi1)) =
        ((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) +ᵣ HPoly.eval env (.node y lo2 hi2))
      rw [CRing.add_assoc, CRing.add_comm (HPoly.eval env (.node y lo2 hi2)) (env x *ᵣ HPoly.eval env hi1), ← CRing.add_assoc]
    · split
      · rw [HPoly.eval_mkNode, ih_lo2]
        change (((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) +ᵣ HPoly.eval env lo2) +ᵣ
          (env y *ᵣ HPoly.eval env hi2)) =
          ((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) +ᵣ
            (HPoly.eval env lo2 +ᵣ (env y *ᵣ HPoly.eval env hi2)))
        rw [CRing.add_assoc]
      · rename_i hxy hyx
        have hxy_eq : x = y := Nat.le_antisymm (Nat.not_lt.mp hyx) (Nat.not_lt.mp hxy)
        subst hxy_eq
        rw [HPoly.eval_mkNode, h_lo, h_hi, HPoly.eval]
        rw [CRing.left_distrib, CRing.add_assoc, CRing.add_assoc]
        apply congrArg (CRing.add (HPoly.eval env lo1))
        rw [← CRing.add_assoc (HPoly.eval env lo2), CRing.add_comm (HPoly.eval env lo2) (env x *ᵣ HPoly.eval env hi1)]
        rw [CRing.add_assoc, ← CRing.add_assoc]

theorem HPoly.eval_add (env : Nat → R) (p q : HPoly) :
    HPoly.eval env (HPoly.add p q) = (HPoly.eval env p +ᵣ HPoly.eval env q) := by
  induction p generalizing q with
  | const a => exact HPoly.eval_addConst env a q
  | node x lo1 hi1 ih_lo1 ih_hi1 =>
    exact HPoly.eval_addNodeAux env x lo1 hi1 (HPoly.add lo1) (HPoly.add hi1) ih_lo1 ih_hi1 q

theorem HPoly.eval_mulX (env : Nat → R) (x : Nat) (p : HPoly) :
    HPoly.eval env (HPoly.mulX x p) = (env x *ᵣ HPoly.eval env p) := by
  induction p with
  | const c =>
    cases c with
    | ofNat n =>
      cases n with
      | zero =>
        change CRing.zero = (env x *ᵣ CRing.zero)
        exact (mul_zero_r (env x)).symm
      | succ k =>
        change (CRing.zero +ᵣ (env x *ᵣ ofIntR (Int.ofNat (k + 1)))) =
          (env x *ᵣ ofIntR (Int.ofNat (k + 1)))
        exact CRing.zero_add _
    | negSucc k =>
      change (CRing.zero +ᵣ (env x *ᵣ ofIntR (Int.negSucc k))) =
        (env x *ᵣ ofIntR (Int.negSucc k))
      exact CRing.zero_add _
  | node y lo hi ih_lo ih_hi =>
    simp only [HPoly.mulX]
    split
    · change (CRing.zero +ᵣ (env x *ᵣ HPoly.eval env (.node y lo hi))) = _
      exact CRing.zero_add _
    · split
      · rw [HPoly.eval_mkNode, ih_lo, ih_hi]
        change ((env x *ᵣ HPoly.eval env lo) +ᵣ (env y *ᵣ (env x *ᵣ HPoly.eval env hi))) =
          (env x *ᵣ (HPoly.eval env lo +ᵣ (env y *ᵣ HPoly.eval env hi)))
        rw [CRing.left_distrib, ← CRing.mul_assoc, CRing.mul_comm (env y) (env x), CRing.mul_assoc]
      · change (CRing.zero +ᵣ (env x *ᵣ HPoly.eval env (.node y lo hi))) = _
        exact CRing.zero_add _

theorem HPoly.eval_mulConst (env : Nat → R) (a : Int) (q : HPoly) :
    HPoly.eval env (HPoly.mulConst a q) = (ofIntR a *ᵣ HPoly.eval env q) := by
  induction q with
  | const b => exact ofIntR_mul a b
  | node y lo hi ih_lo ih_hi =>
    simp only [HPoly.mulConst, HPoly.eval_mkNode, HPoly.eval]
    rw [ih_lo, ih_hi, CRing.left_distrib, ← CRing.mul_assoc, CRing.mul_comm (env y) (ofIntR a), CRing.mul_assoc]

theorem HPoly.eval_mulNodeAux (env : Nat → R) (x : Nat) (lo1 hi1 : HPoly)
    (mul_lo1 mul_hi1 : HPoly → HPoly)
    (h_lo : ∀ q, HPoly.eval env (mul_lo1 q) = (HPoly.eval env lo1 *ᵣ HPoly.eval env q))
    (h_hi : ∀ q, HPoly.eval env (mul_hi1 q) = (HPoly.eval env hi1 *ᵣ HPoly.eval env q))
    (q : HPoly) :
    HPoly.eval env (HPoly.mulNodeAux x mul_lo1 mul_hi1 q) =
      ((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) *ᵣ HPoly.eval env q) := by
  induction q with
  | const b =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change CRing.zero = (_ *ᵣ CRing.zero)
        exact (mul_zero_r _).symm
      | succ m =>
        simp only [HPoly.mulNodeAux, HPoly.eval_mkNode, h_lo, h_hi]
        rw [right_distrib_r, CRing.mul_assoc]
    | negSucc m =>
      simp only [HPoly.mulNodeAux, HPoly.eval_mkNode, h_lo, h_hi]
      rw [right_distrib_r, CRing.mul_assoc]
  | node y lo2 hi2 ih_lo2 ih_hi2 =>
    simp only [HPoly.mulNodeAux]
    split
    · rw [HPoly.eval_mkNode, h_lo, h_hi, right_distrib_r, CRing.mul_assoc]
    · split
      · rw [HPoly.eval_mkNode, ih_lo2, ih_hi2]
        change (((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) *ᵣ HPoly.eval env lo2) +ᵣ
          (env y *ᵣ ((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) *ᵣ HPoly.eval env hi2))) =
          ((HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)) *ᵣ
            (HPoly.eval env lo2 +ᵣ (env y *ᵣ HPoly.eval env hi2)))
        rw [CRing.left_distrib, ← CRing.mul_assoc, CRing.mul_comm (env y) (HPoly.eval env lo1 +ᵣ (env x *ᵣ HPoly.eval env hi1)), CRing.mul_assoc]
      · rename_i hxy hyx
        have hxy_eq : x = y := Nat.le_antisymm (Nat.not_lt.mp hyx) (Nat.not_lt.mp hxy)
        subst hxy_eq
        simp only [HPoly.eval_add, HPoly.eval_mulX, h_lo, h_hi, HPoly.eval]
        generalize HPoly.eval env lo1 = a
        generalize HPoly.eval env hi1 = b
        generalize HPoly.eval env lo2 = c
        generalize HPoly.eval env hi2 = d
        generalize env x = vx
        rw [CRing.left_distrib (a +ᵣ (vx *ᵣ b)) c (vx *ᵣ d),
            right_distrib_r a (vx *ᵣ b) c,
            right_distrib_r a (vx *ᵣ b) (vx *ᵣ d)]
        rw [CRing.add_assoc (a *ᵣ c)]
        apply congrArg (CRing.add (a *ᵣ c))
        rw [CRing.left_distrib vx ((a *ᵣ d) +ᵣ (b *ᵣ c)) (vx *ᵣ (b *ᵣ d))]
        rw [CRing.left_distrib vx (a *ᵣ d) (b *ᵣ c)]
        have t1 : (vx *ᵣ (b *ᵣ c)) = ((vx *ᵣ b) *ᵣ c) := by rw [CRing.mul_assoc]
        have t2 : (vx *ᵣ (a *ᵣ d)) = (a *ᵣ (vx *ᵣ d)) := by
          rw [← CRing.mul_assoc, CRing.mul_comm vx a, CRing.mul_assoc]
        have t3 : (vx *ᵣ (vx *ᵣ (b *ᵣ d))) = ((vx *ᵣ b) *ᵣ (vx *ᵣ d)) := by
          rw [← CRing.mul_assoc vx b d, CRing.mul_comm (vx *ᵣ b) d]
          rw [← CRing.mul_assoc vx d (vx *ᵣ b), CRing.mul_comm vx d, CRing.mul_comm (d *ᵣ vx) (vx *ᵣ b)]
        rw [t1, t2, t3]
        rw [CRing.add_comm (a *ᵣ (vx *ᵣ d)) ((vx *ᵣ b) *ᵣ c)]
        rw [CRing.add_assoc ((vx *ᵣ b) *ᵣ c) (a *ᵣ (vx *ᵣ d)) ((vx *ᵣ b) *ᵣ (vx *ᵣ d))]

theorem HPoly.eval_mul (env : Nat → R) (p q : HPoly) :
    HPoly.eval env (HPoly.mul p q) = (HPoly.eval env p *ᵣ HPoly.eval env q) := by
  induction p generalizing q with
  | const a =>
    cases a with
    | ofNat n =>
      cases n with
      | zero =>
        change CRing.zero = (CRing.zero *ᵣ HPoly.eval env q)
        exact (zero_mul_r (HPoly.eval env q)).symm
      | succ k =>
        exact HPoly.eval_mulConst env (Int.ofNat (k + 1)) q
    | negSucc k =>
      exact HPoly.eval_mulConst env (Int.negSucc k) q
  | node x lo1 hi1 ih_lo1 ih_hi1 =>
    exact HPoly.eval_mulNodeAux env x lo1 hi1 (HPoly.mul lo1) (HPoly.mul hi1) ih_lo1 ih_hi1 q

end HPolySoundness

inductive RExpr where
  | const : Int → RExpr
  | var : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  deriving Repr

def RExpr.eval {R : Type} [CRing R] (env : Nat → R) : RExpr → R
  | .const c => ofIntR c
  | .var k => env k
  | .add a b => (RExpr.eval env a +ᵣ RExpr.eval env b)
  | .neg a => (-ᵣ(RExpr.eval env a))
  | .sub a b => (RExpr.eval env a -ᵣ RExpr.eval env b)
  | .mul a b => (RExpr.eval env a *ᵣ RExpr.eval env b)

def RExpr.norm : RExpr → HPoly
  | .const c => .const c
  | .var k => .mkNode k (.const 0) (.const 1)
  | .add a b => HPoly.add (RExpr.norm a) (RExpr.norm b)
  | .neg a => HPoly.neg (RExpr.norm a)
  | .sub a b => HPoly.sub (RExpr.norm a) (RExpr.norm b)
  | .mul a b => HPoly.mul (RExpr.norm a) (RExpr.norm b)

theorem RExpr.eval_norm {R : Type} [CRing R] (env : Nat → R) (e : RExpr) :
    HPoly.eval env (RExpr.norm e) = RExpr.eval env e := by
  induction e with
  | const c => rfl
  | var k =>
    simp only [RExpr.norm, HPoly.eval_mkNode, HPoly.eval, RExpr.eval, ofIntR_zero, ofIntR_one]
    rw [mul_one_r, CRing.zero_add]
  | add a b iha ihb =>
    simp only [RExpr.norm, HPoly.eval_add, RExpr.eval, iha, ihb]
  | neg a iha =>
    simp only [RExpr.norm, HPoly.eval_neg, RExpr.eval, iha]
  | sub a b iha ihb =>
    simp only [RExpr.norm, HPoly.sub, HPoly.eval_add, HPoly.eval_neg, RExpr.eval, iha, ihb]
  | mul a b iha ihb =>
    simp only [RExpr.norm, HPoly.eval_mul, RExpr.eval, iha, ihb]

theorem RExpr.eq_of_norm {R : Type} [CRing R] (env : Nat → R) (e1 e2 : RExpr)
    (h : RExpr.norm e1 = RExpr.norm e2) :
    RExpr.eval env e1 = RExpr.eval env e2 := by
  rw [← RExpr.eval_norm env e1, ← RExpr.eval_norm env e2, h]

/-! ## 3. The Bow-Tie Polynomial B(p,r,s,t,u), Symmetries, and Boundary Reductions -/

section BowtieAlgebra
variable {R : Type} [CRing R]

def checkerboardPoly (p r s t : R) : R :=
  CRing.one -ᵣ p*ᵣr -ᵣ p*ᵣs -ᵣ r*ᵣs -ᵣ p*ᵣt -ᵣ r*ᵣt -ᵣ s*ᵣt
    +ᵣ p*ᵣr*ᵣs +ᵣ p*ᵣr*ᵣt +ᵣ p*ᵣs*ᵣt +ᵣ r*ᵣs*ᵣt

def bowtiePoly (p r s t u : R) : R :=
  CRing.one -ᵣ u -ᵣ p*ᵣr -ᵣ p*ᵣs -ᵣ r*ᵣs -ᵣ p*ᵣt -ᵣ r*ᵣt -ᵣ s*ᵣt
    +ᵣ p*ᵣr*ᵣs +ᵣ p*ᵣr*ᵣt +ᵣ p*ᵣs*ᵣt +ᵣ r*ᵣs*ᵣt +ᵣ p*ᵣr*ᵣu +ᵣ s*ᵣt*ᵣu -ᵣ p*ᵣr*ᵣs*ᵣt*ᵣu

def triCritPoly (a b c : R) : R :=
  a*ᵣb*ᵣc -ᵣ a -ᵣ b -ᵣ c +ᵣ CRing.one

def dBdp (_p r s t u : R) : R :=
  -ᵣ(r *ᵣ (CRing.one -ᵣ s*ᵣt) *ᵣ (CRing.one -ᵣ u)) -ᵣ (CRing.one -ᵣ r) *ᵣ (s +ᵣ t -ᵣ s*ᵣt)

def dBdr (p _r s t u : R) : R :=
  -ᵣ(p *ᵣ (CRing.one -ᵣ s*ᵣt) *ᵣ (CRing.one -ᵣ u)) -ᵣ (CRing.one -ᵣ p) *ᵣ (s +ᵣ t -ᵣ s*ᵣt)

def dBds (p r _s t u : R) : R :=
  -ᵣ(t *ᵣ (CRing.one -ᵣ p*ᵣr) *ᵣ (CRing.one -ᵣ u)) -ᵣ (CRing.one -ᵣ t) *ᵣ (p +ᵣ r -ᵣ p*ᵣr)

def dBdt (p r s _t u : R) : R :=
  -ᵣ(s *ᵣ (CRing.one -ᵣ p*ᵣr) *ᵣ (CRing.one -ᵣ u)) -ᵣ (CRing.one -ᵣ s) *ᵣ (p +ᵣ r -ᵣ p*ᵣr)

def dBdu (p r s t _u : R) : R :=
  -ᵣ((CRing.one -ᵣ p*ᵣr) *ᵣ (CRing.one -ᵣ s*ᵣt))

private def env5 (p r s t u : R) : Nat → R
  | 0 => p | 1 => r | 2 => s | 3 => t | 4 => u | _ => CRing.zero

private def ep : RExpr := .var 0
private def er : RExpr := .var 1
private def es : RExpr := .var 2
private def et : RExpr := .var 3
private def eu : RExpr := .var 4
private def e1 : RExpr := .const 1

private def eC (p r s t : RExpr) : RExpr :=
  .add (.add (.add (.add (.sub (.sub (.sub (.sub (.sub (.sub e1 (.mul p r)) (.mul p s)) (.mul r s)) (.mul p t)) (.mul r t)) (.mul s t)) (.mul (.mul p r) s)) (.mul (.mul p r) t)) (.mul (.mul p s) t)) (.mul (.mul r s) t)

private def eB (p r s t u : RExpr) : RExpr :=
  .sub (.add (.add (.add (.add (.add (.add (.sub (.sub (.sub (.sub (.sub (.sub (.sub e1 u) (.mul p r)) (.mul p s)) (.mul r s)) (.mul p t)) (.mul r t)) (.mul s t)) (.mul (.mul p r) s)) (.mul (.mul p r) t)) (.mul (.mul p s) t)) (.mul (.mul r s) t)) (.mul (.mul p r) u)) (.mul (.mul s t) u)) (.mul (.mul (.mul (.mul p r) s) t) u)

theorem bowtie_factor_id (p r s t u : R) :
    bowtiePoly p r s t u =
      (CRing.one -ᵣ p*ᵣr) *ᵣ (CRing.one -ᵣ s*ᵣt) *ᵣ (CRing.one -ᵣ u)
        -ᵣ (p +ᵣ r -ᵣ p*ᵣr) *ᵣ (s +ᵣ t -ᵣ s*ᵣt) := by
  let rhs : RExpr :=
    .sub (.mul (.mul (.sub e1 (.mul ep er)) (.sub e1 (.mul es et))) (.sub e1 eu))
         (.mul (.sub (.add ep er) (.mul ep er)) (.sub (.add es et) (.mul es et)))
  exact RExpr.eq_of_norm (env5 p r s t u) (eB ep er es et eu) rhs rfl

theorem bowtie_checkerboard_decomp (p r s t u : R) :
    bowtiePoly p r s t u =
      checkerboardPoly p r s t -ᵣ u *ᵣ (CRing.one -ᵣ p*ᵣr) *ᵣ (CRing.one -ᵣ s*ᵣt) := by
  let rhs : RExpr :=
    .sub (eC ep er es et) (.mul (.mul eu (.sub e1 (.mul ep er))) (.sub e1 (.mul es et)))
  exact RExpr.eq_of_norm (env5 p r s t u) (eB ep er es et eu) rhs rfl

theorem bowtie_clearing_denominators (p r s t u : R) :
    let n1 := CRing.one -ᵣ p -ᵣ r
    let d1 := CRing.one -ᵣ p*ᵣr
    let n2 := CRing.one -ᵣ s -ᵣ t
    let d2 := CRing.one -ᵣ s*ᵣt
    d1 *ᵣ d2 *ᵣ u -ᵣ (n1 *ᵣ d2 +ᵣ d1 *ᵣ n2 -ᵣ n1 *ᵣ n2) = -ᵣ(bowtiePoly p r s t u) := by
  let n1 : RExpr := .sub (.sub e1 ep) er
  let d1 : RExpr := .sub e1 (.mul ep er)
  let n2 : RExpr := .sub (.sub e1 es) et
  let d2 : RExpr := .sub e1 (.mul es et)
  let lhs : RExpr := .sub (.mul (.mul d1 d2) eu) (.sub (.add (.mul n1 d2) (.mul d1 n2)) (.mul n1 n2))
  exact RExpr.eq_of_norm (env5 p r s t u) lhs (.neg (eB ep er es et eu)) rfl

theorem bowtie_dual_series_clearing (p r s t u : R) :
    let n1 := CRing.one -ᵣ p -ᵣ r
    let d1 := CRing.one -ᵣ p*ᵣr
    let n2 := CRing.one -ᵣ s -ᵣ t
    let d2 := CRing.one -ᵣ s*ᵣt
    (d1 -ᵣ n1) *ᵣ (d2 -ᵣ n2) -ᵣ d1 *ᵣ d2 *ᵣ (CRing.one -ᵣ u) = -ᵣ(bowtiePoly p r s t u) := by
  let n1 : RExpr := .sub (.sub e1 ep) er
  let d1 : RExpr := .sub e1 (.mul ep er)
  let n2 : RExpr := .sub (.sub e1 es) et
  let d2 : RExpr := .sub e1 (.mul es et)
  let lhs : RExpr := .sub (.mul (.sub d1 n1) (.sub d2 n2)) (.mul (.mul d1 d2) (.sub e1 eu))
  exact RExpr.eq_of_norm (env5 p r s t u) lhs (.neg (eB ep er es et eu)) rfl

theorem bowtie_symm_pr (p r s t u : R) : bowtiePoly p r s t u = bowtiePoly r p s t u :=
  RExpr.eq_of_norm (env5 p r s t u) (eB ep er es et eu) (eB er ep es et eu) rfl

theorem bowtie_symm_st (p r s t u : R) : bowtiePoly p r s t u = bowtiePoly p r t s u :=
  RExpr.eq_of_norm (env5 p r s t u) (eB ep er es et eu) (eB ep er et es eu) rfl

theorem bowtie_symm_lr (p r s t u : R) : bowtiePoly p r s t u = bowtiePoly s t p r u :=
  RExpr.eq_of_norm (env5 p r s t u) (eB ep er es et eu) (eB es et ep er eu) rfl

theorem checkerboard_S4_swap12 (p r s t : R) : checkerboardPoly p r s t = checkerboardPoly r p s t :=
  RExpr.eq_of_norm (env5 p r s t CRing.zero) (eC ep er es et) (eC er ep es et) rfl

theorem checkerboard_S4_swap23 (p r s t : R) : checkerboardPoly p r s t = checkerboardPoly p s r t :=
  RExpr.eq_of_norm (env5 p r s t CRing.zero) (eC ep er es et) (eC ep es er et) rfl

theorem checkerboard_S4_swap34 (p r s t : R) : checkerboardPoly p r s t = checkerboardPoly p r t s :=
  RExpr.eq_of_norm (env5 p r s t CRing.zero) (eC ep er es et) (eC ep er et es) rfl

theorem bowtie_linear_p (p r s t u : R) :
    bowtiePoly p r s t u = bowtiePoly CRing.zero r s t u +ᵣ p *ᵣ dBdp p r s t u := by
  let dp : RExpr :=
    .sub (.neg (.mul (.mul er (.sub e1 (.mul es et))) (.sub e1 eu)))
         (.mul (.sub e1 er) (.sub (.add es et) (.mul es et)))
  exact RExpr.eq_of_norm (env5 p r s t u)
    (eB ep er es et eu) (.add (eB (.const 0) er es et eu) (.mul ep dp)) rfl

theorem bowtie_linear_u (p r s t u : R) :
    bowtiePoly p r s t u = bowtiePoly p r s t CRing.zero +ᵣ u *ᵣ dBdu p r s t u := by
  let du : RExpr := .neg (.mul (.sub e1 (.mul ep er)) (.sub e1 (.mul es et)))
  exact RExpr.eq_of_norm (env5 p r s t u)
    (eB ep er es et eu) (.add (eB ep er es et (.const 0)) (.mul eu du)) rfl

theorem bowtie_diff_p (p p' r s t u : R) :
    bowtiePoly p' r s t u -ᵣ bowtiePoly p r s t u = (p' -ᵣ p) *ᵣ dBdp p r s t u := by
  have h1 := bowtie_linear_p p' r s t u
  have h2 := bowtie_linear_p p r s t u
  change bowtiePoly p' r s t u = bowtiePoly CRing.zero r s t u +ᵣ (p' *ᵣ dBdp p r s t u) at h1
  change bowtiePoly p r s t u = bowtiePoly CRing.zero r s t u +ᵣ (p *ᵣ dBdp p r s t u) at h2
  rw [h1, h2]
  exact linear_diff_id (bowtiePoly CRing.zero r s t u) (dBdp p r s t u) p p'

theorem bowtie_diff_r (p r r' s t u : R) :
    bowtiePoly p r' s t u -ᵣ bowtiePoly p r s t u = (r' -ᵣ r) *ᵣ dBdr p r s t u := by
  rw [bowtie_symm_pr p r' s t u, bowtie_symm_pr p r s t u]
  exact bowtie_diff_p r r' p s t u

theorem bowtie_diff_s (p r s s' t u : R) :
    bowtiePoly p r s' t u -ᵣ bowtiePoly p r s t u = (s' -ᵣ s) *ᵣ dBds p r s t u := by
  rw [bowtie_symm_lr p r s' t u, bowtie_symm_lr p r s t u]
  exact bowtie_diff_p s s' t p r u

theorem bowtie_diff_t (p r s t t' u : R) :
    bowtiePoly p r s t' u -ᵣ bowtiePoly p r s t u = (t' -ᵣ t) *ᵣ dBdt p r s t u := by
  rw [bowtie_symm_lr p r s t' u, bowtie_symm_lr p r s t u]
  rw [bowtie_symm_pr s t' p r u, bowtie_symm_pr s t p r u]
  exact bowtie_diff_p t t' s p r u

theorem bowtie_diff_u (p r s t u u' : R) :
    bowtiePoly p r s t u' -ᵣ bowtiePoly p r s t u = (u' -ᵣ u) *ᵣ dBdu p r s t u := by
  have h1 := bowtie_linear_u p r s t u'
  have h2 := bowtie_linear_u p r s t u
  change bowtiePoly p r s t u' = bowtiePoly p r s t CRing.zero +ᵣ (u' *ᵣ dBdu p r s t u) at h1
  change bowtiePoly p r s t u = bowtiePoly p r s t CRing.zero +ᵣ (u *ᵣ dBdu p r s t u) at h2
  rw [h1, h2]
  exact linear_diff_id (bowtiePoly p r s t CRing.zero) (dBdu p r s t u) u u'

theorem bowtie_checkerboard_limit (p r s t : R) :
    bowtiePoly p r s t CRing.zero = checkerboardPoly p r s t :=
  RExpr.eq_of_norm (env5 p r s t CRing.zero) (eB ep er es et (.const 0)) (eC ep er es et) rfl

theorem bowtie_triangular_reduction (r s t u : R) :
    let qV := u +ᵣ r -ᵣ u *ᵣ r
    bowtiePoly CRing.one r s t u = triCritPoly qV s t := by
  let rhs : RExpr :=
    let qV := .sub (.add eu er) (.mul eu er)
    .add (.sub (.sub (.sub (.mul (.mul qV es) et) qV) es) et) e1
  exact RExpr.eq_of_norm (env5 CRing.one r s t u) (eB e1 er es et eu) rhs rfl

theorem bowtie_square_reduction (r t u : R) :
    bowtiePoly CRing.zero r CRing.zero t u = CRing.one -ᵣ u -ᵣ r *ᵣ t :=
  RExpr.eq_of_norm (env5 CRing.zero r CRing.zero t u)
    (eB (.const 0) er (.const 0) et eu)
    (.sub (.sub e1 eu) (.mul er et)) rfl

theorem bowtie_hexagonal_reduction (r s t : R) :
    bowtiePoly CRing.zero r s t CRing.zero = CRing.one -ᵣ r*ᵣs -ᵣ r*ᵣt -ᵣ s*ᵣt +ᵣ r*ᵣs*ᵣt :=
  RExpr.eq_of_norm (env5 CRing.zero r s t CRing.zero)
    (eB (.const 0) er es et (.const 0))
    (.add (.sub (.sub (.sub e1 (.mul er es)) (.mul er et)) (.mul es et)) (.mul (.mul er es) et)) rfl

theorem bowtie_chain_1d_reduction (p r u : R) :
    bowtiePoly p r CRing.zero CRing.zero u = (u -ᵣ CRing.one) *ᵣ (p *ᵣ r -ᵣ CRing.one) :=
  RExpr.eq_of_norm (env5 p r CRing.zero CRing.zero u)
    (eB ep er (.const 0) (.const 0) eu)
    (.mul (.sub eu e1) (.sub (.mul ep er) e1)) rfl

end BowtieAlgebra

/-! ## 4. Ordered-Ring Domain Theorems: Exclusion & Monotonicity -/

section BowtieOrder
variable {R : Type} [OrderedCRing R]

def inUnit (x : R) : Prop := CRing.zero ≤ᵣ x ∧ x ≤ᵣ CRing.one
def inOpenUnit (x : R) : Prop := CRing.zero <ᵣ x ∧ x <ᵣ CRing.one

private theorem one_sub_prod_nonneg {a b : R} (ha : inUnit a) (hb : inUnit b) :
    CRing.zero ≤ᵣ (CRing.one -ᵣ a *ᵣ b) := by
  have h1 : (a *ᵣ b) ≤ᵣ (CRing.one *ᵣ CRing.one) := mul_le_mul_of_nonneg_r ha.1 ha.2 hb.1 hb.2
  rw [CRing.one_mul] at h1
  exact sub_nonneg_of_le_r h1

private theorem one_sub_prod_pos {a b : R} (ha : inOpenUnit a) (hb : inOpenUnit b) :
    CRing.zero <ᵣ (CRing.one -ᵣ a *ᵣ b) := by
  have ha1 : (a *ᵣ b) ≤ᵣ (a *ᵣ CRing.one) := mul_le_mul_of_nonneg_left_r (le_of_lt_r ha.1) (le_of_lt_r hb.2)
  rw [mul_one_r] at ha1
  exact sub_pos_of_lt_r (lt_of_le_of_lt_r ha1 ha.2)

private theorem union_prob_nonneg {a b : R} (ha : inUnit a) (hb : inUnit b) :
    CRing.zero ≤ᵣ (a +ᵣ b -ᵣ a *ᵣ b) := by
  have h1 : (a +ᵣ b -ᵣ a *ᵣ b) = (a +ᵣ b *ᵣ (CRing.one -ᵣ a)) := by
    let env2 : Nat → R | 0 => a | 1 => b | _ => CRing.zero
    exact RExpr.eq_of_norm env2
      (.sub (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.add (.var 0) (.mul (.var 1) (.sub e1 (.var 0)))) rfl
  rw [h1]
  have h2 := OrderedCRing.mul_nonneg b (CRing.one -ᵣ a) hb.1 (sub_nonneg_of_le_r ha.2)
  have h3 := add_le_add_r ha.1 h2
  rw [CRing.zero_add] at h3
  exact h3

private theorem union_prob_pos {a b : R} (ha : inOpenUnit a) (hb : inOpenUnit b) :
    CRing.zero <ᵣ (a +ᵣ b -ᵣ a *ᵣ b) := by
  have h1 : (a +ᵣ b -ᵣ a *ᵣ b) = (a +ᵣ b *ᵣ (CRing.one -ᵣ a)) := by
    let env2 : Nat → R | 0 => a | 1 => b | _ => CRing.zero
    exact RExpr.eq_of_norm env2
      (.sub (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.add (.var 0) (.mul (.var 1) (.sub e1 (.var 0)))) rfl
  rw [h1]
  have h2 := OrderedCRing.mul_pos b (CRing.one -ᵣ a) hb.1 (sub_pos_of_lt_r ha.2)
  exact add_pos_of_nonneg_pos_r (le_of_lt_r ha.1) h2

theorem bowtie_neg_of_both_supercritical {p r s t u : R}
    (hp : inUnit p) (hr : inUnit r) (hs : inUnit s) (ht : inUnit t) (hu : inUnit u)
    (hpr : CRing.one <ᵣ (p +ᵣ r)) (hst : CRing.one <ᵣ (s +ᵣ t)) :
    bowtiePoly p r s t u <ᵣ CRing.zero := by
  rw [bowtie_factor_id]
  have hd1 : CRing.zero ≤ᵣ (CRing.one -ᵣ p *ᵣ r) := one_sub_prod_nonneg hp hr
  have hd2 : CRing.zero ≤ᵣ (CRing.one -ᵣ s *ᵣ t) := one_sub_prod_nonneg hs ht
  have h1u : (CRing.one -ᵣ u) ≤ᵣ CRing.one := by
    have hneg := nonpos_of_nonneg_neg_r hu.1
    have hadd := OrderedCRing.add_le_add_left (-ᵣu) CRing.zero CRing.one hneg
    rw [add_zero_r] at hadd
    exact hadd
  have h_gap1 : (CRing.one -ᵣ p *ᵣ r) <ᵣ (p +ᵣ r -ᵣ p *ᵣ r) := add_lt_add_right_r hpr
  have h_gap2 : (CRing.one -ᵣ s *ᵣ t) <ᵣ (s +ᵣ t -ᵣ s *ᵣ t) := add_lt_add_right_r hst
  have hu2_pos : CRing.zero <ᵣ (s +ᵣ t -ᵣ s *ᵣ t) := lt_of_le_of_lt_r hd2 h_gap2
  have h_lhs1 : ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t) *ᵣ (CRing.one -ᵣ u)) ≤ᵣ
      ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t)) := by
    have hprod := OrderedCRing.mul_nonneg _ _ hd1 hd2
    have hle := mul_le_mul_of_nonneg_left_r hprod h1u
    rw [mul_one_r] at hle
    exact hle
  have h_mid : ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t)) ≤ᵣ
      ((CRing.one -ᵣ p *ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) :=
    mul_le_mul_of_nonneg_left_r hd1 (le_of_lt_r h_gap2)
  have h_rhs : ((CRing.one -ᵣ p *ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) <ᵣ
      ((p +ᵣ r -ᵣ p *ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) := by
    rw [CRing.mul_comm _ (s +ᵣ t -ᵣ s *ᵣ t), CRing.mul_comm (p +ᵣ r -ᵣ p *ᵣ r) _]
    exact mul_lt_mul_of_pos_left_r hu2_pos h_gap1
  have h_lt : ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t) *ᵣ (CRing.one -ᵣ u)) <ᵣ
      ((p +ᵣ r -ᵣ p *ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) :=
    lt_of_le_of_lt_r (OrderedCRing.le_trans _ _ _ h_lhs1 h_mid) h_rhs
  have hs_pos := sub_pos_of_lt_r h_lt
  have hneg := neg_lt_zero_of_pos_r hs_pos
  rw [neg_add_r, neg_neg_r, CRing.add_comm] at hneg
  exact hneg

theorem bowtie_nonpos_when_both_ge_one {p r s t u : R}
    (hp : inUnit p) (hr : inUnit r) (hs : inUnit s) (ht : inUnit t) (hu : inUnit u)
    (hpr : CRing.one ≤ᵣ (p +ᵣ r)) (hst : CRing.one ≤ᵣ (s +ᵣ t)) :
    bowtiePoly p r s t u ≤ᵣ CRing.zero := by
  rw [bowtie_factor_id]
  have hd1 : CRing.zero ≤ᵣ (CRing.one -ᵣ p *ᵣ r) := one_sub_prod_nonneg hp hr
  have hd2 : CRing.zero ≤ᵣ (CRing.one -ᵣ s *ᵣ t) := one_sub_prod_nonneg hs ht
  have h1u : (CRing.one -ᵣ u) ≤ᵣ CRing.one := by
    have hneg := nonpos_of_nonneg_neg_r hu.1
    have hadd := OrderedCRing.add_le_add_left (-ᵣu) CRing.zero CRing.one hneg
    rw [add_zero_r] at hadd
    exact hadd
  have h_gap1 : (CRing.one -ᵣ p *ᵣ r) ≤ᵣ (p +ᵣ r -ᵣ p *ᵣ r) := by
    have h := OrderedCRing.add_le_add_left CRing.one (p +ᵣ r) (-ᵣ(p *ᵣ r)) hpr
    rw [CRing.add_comm (-ᵣ(p *ᵣ r)) CRing.one, CRing.add_comm (-ᵣ(p *ᵣ r)) (p +ᵣ r)] at h
    exact h
  have h_gap2 : (CRing.one -ᵣ s *ᵣ t) ≤ᵣ (s +ᵣ t -ᵣ s *ᵣ t) := by
    have h := OrderedCRing.add_le_add_left CRing.one (s +ᵣ t) (-ᵣ(s *ᵣ t)) hst
    rw [CRing.add_comm (-ᵣ(s *ᵣ t)) CRing.one, CRing.add_comm (-ᵣ(s *ᵣ t)) (s +ᵣ t)] at h
    exact h
  have h_lhs1 : ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t) *ᵣ (CRing.one -ᵣ u)) ≤ᵣ
      ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t)) := by
    have hprod := OrderedCRing.mul_nonneg _ _ hd1 hd2
    have hle := mul_le_mul_of_nonneg_left_r hprod h1u
    rw [mul_one_r] at hle
    exact hle
  have h_rhs : ((CRing.one -ᵣ p *ᵣ r) *ᵣ (CRing.one -ᵣ s *ᵣ t)) ≤ᵣ
      ((p +ᵣ r -ᵣ p *ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) :=
    mul_le_mul_of_nonneg_r hd1 h_gap1 hd2 h_gap2
  have hle := OrderedCRing.le_trans _ _ _ h_lhs1 h_rhs
  have hs_nn := sub_nonneg_of_le_r hle
  have hnp := nonpos_of_nonneg_neg_r hs_nn
  rw [neg_add_r, neg_neg_r, CRing.add_comm] at hnp
  exact hnp

theorem dBdp_nonpos {p r s t u : R}
    (hr : inUnit r) (hs : inUnit s) (ht : inUnit t) (hu : inUnit u) :
    dBdp p r s t u ≤ᵣ CRing.zero := by
  unfold dBdp
  have t1 : CRing.zero ≤ᵣ (r *ᵣ (CRing.one -ᵣ s *ᵣ t) *ᵣ (CRing.one -ᵣ u)) :=
    OrderedCRing.mul_nonneg _ _ (OrderedCRing.mul_nonneg _ _ hr.1 (one_sub_prod_nonneg hs ht)) (sub_nonneg_of_le_r hu.2)
  have t2 : CRing.zero ≤ᵣ ((CRing.one -ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) :=
    OrderedCRing.mul_nonneg _ _ (sub_nonneg_of_le_r hr.2) (union_prob_nonneg hs ht)
  exact add_nonpos_r (nonpos_of_nonneg_neg_r t1) (nonpos_of_nonneg_neg_r t2)

theorem dBdu_nonpos {p r s t u : R}
    (hp : inUnit p) (hr : inUnit r) (hs : inUnit s) (ht : inUnit t) :
    dBdu p r s t u ≤ᵣ CRing.zero := by
  unfold dBdu
  exact nonpos_of_nonneg_neg_r (OrderedCRing.mul_nonneg _ _ (one_sub_prod_nonneg hp hr) (one_sub_prod_nonneg hs ht))

theorem dBdp_neg_interior {p r s t u : R}
    (hr : inOpenUnit r) (hs : inOpenUnit s) (ht : inOpenUnit t) (hu : inOpenUnit u) :
    dBdp p r s t u <ᵣ CRing.zero := by
  unfold dBdp
  have t1 : CRing.zero <ᵣ (r *ᵣ (CRing.one -ᵣ s *ᵣ t) *ᵣ (CRing.one -ᵣ u)) :=
    OrderedCRing.mul_pos _ _ (OrderedCRing.mul_pos _ _ hr.1 (one_sub_prod_pos hs ht)) (sub_pos_of_lt_r hu.2)
  have t2 : CRing.zero ≤ᵣ ((CRing.one -ᵣ r) *ᵣ (s +ᵣ t -ᵣ s *ᵣ t)) :=
    OrderedCRing.mul_nonneg _ _ (le_of_lt_r (sub_pos_of_lt_r hr.2)) (le_of_lt_r (union_prob_pos hs ht))
  exact add_neg_of_neg_nonpos_r (neg_lt_zero_of_pos_r t1) (nonpos_of_nonneg_neg_r t2)

theorem dBdu_neg_interior {p r s t u : R}
    (hp : inOpenUnit p) (hr : inOpenUnit r) (hs : inOpenUnit s) (ht : inOpenUnit t) :
    dBdu p r s t u <ᵣ CRing.zero := by
  unfold dBdu
  exact neg_lt_zero_of_pos_r (OrderedCRing.mul_pos _ _ (one_sub_prod_pos hp hr) (one_sub_prod_pos hs ht))

theorem bowtie_antitone_p {p p' r s t u : R}
    (hpp' : p ≤ᵣ p') (hr : inUnit r) (hs : inUnit s) (ht : inUnit t) (hu : inUnit u) :
    bowtiePoly p' r s t u ≤ᵣ bowtiePoly p r s t u := by
  apply le_of_sub_nonneg_r
  have hdiff := bowtie_diff_p p p' r s t u
  have hid : (bowtiePoly p r s t u -ᵣ bowtiePoly p' r s t u) = ((p' -ᵣ p) *ᵣ (-ᵣ dBdp p r s t u)) := by
    have hneg := congrArg CRing.neg hdiff
    dsimp only at hneg
    rw [neg_add_r, neg_neg_r, CRing.add_comm, ← neg_mul_right_r] at hneg
    exact hneg
  rw [hid]
  have hd_nn : CRing.zero ≤ᵣ (-ᵣ dBdp p r s t u) := by
    have h := sub_nonneg_of_le_r (dBdp_nonpos (p := p) hr hs ht hu)
    dsimp only at h
    rw [CRing.zero_add] at h
    exact h
  exact OrderedCRing.mul_nonneg _ _ (sub_nonneg_of_le_r hpp') hd_nn

theorem bowtie_antitone {p p' r r' s s' t t' u u' : R}
    (hp' : inUnit p') (hr : inUnit r) (hr' : inUnit r')
    (hs : inUnit s) (hs' : inUnit s') (ht : inUnit t) (ht' : inUnit t')
    (hu : inUnit u)
    (le_p : p ≤ᵣ p') (le_r : r ≤ᵣ r') (le_s : s ≤ᵣ s') (le_t : t ≤ᵣ t') (le_u : u ≤ᵣ u') :
    bowtiePoly p' r' s' t' u' ≤ᵣ bowtiePoly p r s t u := by
  have step1 : bowtiePoly p' r s t u ≤ᵣ bowtiePoly p r s t u := bowtie_antitone_p le_p hr hs ht hu
  have step2 : bowtiePoly p' r' s t u ≤ᵣ bowtiePoly p' r s t u := by
    rw [bowtie_symm_pr p' r' s t u, bowtie_symm_pr p' r s t u]
    exact bowtie_antitone_p le_r hp' hs ht hu
  have step3 : bowtiePoly p' r' s' t u ≤ᵣ bowtiePoly p' r' s t u := by
    rw [bowtie_symm_lr p' r' s' t u, bowtie_symm_lr p' r' s t u]
    exact bowtie_antitone_p le_s ht hp' hr' hu
  have step4 : bowtiePoly p' r' s' t' u ≤ᵣ bowtiePoly p' r' s' t u := by
    rw [bowtie_symm_lr p' r' s' t' u, bowtie_symm_lr p' r' s' t u]
    rw [bowtie_symm_pr s' t' p' r' u, bowtie_symm_pr s' t p' r' u]
    exact bowtie_antitone_p le_t hs' hp' hr' hu
  have step5 : bowtiePoly p' r' s' t' u' ≤ᵣ bowtiePoly p' r' s' t' u := by
    apply le_of_sub_nonneg_r
    have hdiff := bowtie_diff_u p' r' s' t' u u'
    have hid : (bowtiePoly p' r' s' t' u -ᵣ bowtiePoly p' r' s' t' u') = ((u' -ᵣ u) *ᵣ (-ᵣ dBdu p' r' s' t' u)) := by
      have hneg := congrArg CRing.neg hdiff
      dsimp only at hneg
      rw [neg_add_r, neg_neg_r, CRing.add_comm, ← neg_mul_right_r] at hneg
      exact hneg
    rw [hid]
    have hd_nn : CRing.zero ≤ᵣ (-ᵣ dBdu p' r' s' t' u) := by
      have h := sub_nonneg_of_le_r (dBdu_nonpos (u := u) hp' hr' hs' ht')
      dsimp only at h
      rw [CRing.zero_add] at h
      exact h
    exact OrderedCRing.mul_nonneg _ _ (sub_nonneg_of_le_r le_u) hd_nn
  exact OrderedCRing.le_trans _ _ _ step5
    (OrderedCRing.le_trans _ _ _ step4
      (OrderedCRing.le_trans _ _ _ step3
        (OrderedCRing.le_trans _ _ _ step2 step1)))

theorem bowtie_strict_antitone_p {p p' r s t u : R}
    (hpp' : p <ᵣ p') (hr : inOpenUnit r) (hs : inOpenUnit s) (ht : inOpenUnit t) (hu : inOpenUnit u) :
    bowtiePoly p' r s t u <ᵣ bowtiePoly p r s t u := by
  apply lt_of_sub_pos_r
  have hdiff := bowtie_diff_p p p' r s t u
  have hid : (bowtiePoly p r s t u -ᵣ bowtiePoly p' r s t u) = ((p' -ᵣ p) *ᵣ (-ᵣ dBdp p r s t u)) := by
    have hneg := congrArg CRing.neg hdiff
    dsimp only at hneg
    rw [neg_add_r, neg_neg_r, CRing.add_comm, ← neg_mul_right_r] at hneg
    exact hneg
  rw [hid]
  have hd_pos : CRing.zero <ᵣ (-ᵣ dBdp p r s t u) := by
    have h := sub_pos_of_lt_r (dBdp_neg_interior (p := p) hr hs ht hu)
    dsimp only at h
    rw [CRing.zero_add] at h
    exact h
  exact OrderedCRing.mul_pos _ _ (sub_pos_of_lt_r hpp') hd_pos

theorem bowtie_strict_antitone_u {p r s t u u' : R}
    (huu' : u <ᵣ u') (hp : inOpenUnit p) (hr : inOpenUnit r) (hs : inOpenUnit s) (ht : inOpenUnit t) :
    bowtiePoly p r s t u' <ᵣ bowtiePoly p r s t u := by
  apply lt_of_sub_pos_r
  have hdiff := bowtie_diff_u p r s t u u'
  have hid : (bowtiePoly p r s t u -ᵣ bowtiePoly p r s t u') = ((u' -ᵣ u) *ᵣ (-ᵣ dBdu p r s t u)) := by
    have hneg := congrArg CRing.neg hdiff
    dsimp only at hneg
    rw [neg_add_r, neg_neg_r, CRing.add_comm, ← neg_mul_right_r] at hneg
    exact hneg
  rw [hid]
  have hd_pos : CRing.zero <ᵣ (-ᵣ dBdu p r s t u) := by
    have h := sub_pos_of_lt_r (dBdu_neg_interior (u := u) hp hr hs ht)
    dsimp only at h
    rw [CRing.zero_add] at h
    exact h
  exact OrderedCRing.mul_pos _ _ (sub_pos_of_lt_r huu') hd_pos

end BowtieOrder

/-! ## 5. Negative-Parameter Balancing Mechanism & Local Star-Triangle Equivalence -/

inductive TriPart where
  | all   -- {1, 2, 3}
  | e12   -- {1, 2}, {3}
  | e13   -- {1, 3}, {2}
  | e23   -- {2, 3}, {1}
  | none  -- {1}, {2}, {3}
  deriving DecidableEq, Repr

def triConn (w12 w13 w23 : Bool) : TriPart :=
  match w12, w13, w23 with
  | true,  true,  _     => .all
  | true,  false, true  => .all
  | false, true,  true  => .all
  | true,  false, false => .e12
  | false, true,  false => .e13
  | false, false, true  => .e23
  | false, false, false => .none

def starConn (w1 w2 w3 : Bool) : TriPart :=
  match w1, w2, w3 with
  | true,  true,  true  => .all
  | true,  true,  false => .e12
  | true,  false, true  => .e13
  | false, true,  true  => .e23
  | _,     _,     _     => .none

section BalancingMechanism
variable {R : Type} [CRing R]

private def edgeWtC (x : R) (b : Bool) : R := if b then x else CRing.one -ᵣ x

private def sum8Tree (f : Bool → Bool → Bool → R) : R :=
  ((f false false false +ᵣ f false false true) +ᵣ (f false true false +ᵣ f false true true)) +ᵣ
  ((f true  false false +ᵣ f true  false true) +ᵣ (f true  true false +ᵣ f true  true true))

def triWeight (a b c : R) (π : TriPart) : R :=
  sum8Tree fun w12 w13 w23 =>
    if triConn w12 w13 w23 == π then edgeWtC c w12 *ᵣ edgeWtC b w13 *ᵣ edgeWtC a w23 else CRing.zero

def starWeight (a' b' c' : R) (π : TriPart) : R :=
  sum8Tree fun w1 w2 w3 =>
    if starConn w1 w2 w3 == π then edgeWtC a' w1 *ᵣ edgeWtC b' w2 *ᵣ edgeWtC c' w3 else CRing.zero

def sumTriPart (f : TriPart → R) : R :=
  f .all +ᵣ f .e12 +ᵣ f .e13 +ᵣ f .e23 +ᵣ f .none

private def env3C (a b c : R) : Nat → R
  | 0 => a | 1 => b | 2 => c | _ => CRing.zero

private def triWtExprC (π : TriPart) : RExpr :=
  let ew (v : Nat) (flag : Bool) : RExpr := if flag then .var v else .sub (.const 1) (.var v)
  let term (w12 w13 w23 : Bool) : RExpr :=
    if triConn w12 w13 w23 == π then .mul (.mul (ew 2 w12) (ew 1 w13)) (ew 0 w23) else .const 0
  .add (.add (.add (term false false false) (term false false true))
             (.add (term false true false) (term false true true)))
       (.add (.add (term true false false) (term true false true))
             (.add (term true true false) (term true true true)))

private def starWtExprC (π : TriPart) : RExpr :=
  let ew (v : Nat) (flag : Bool) : RExpr :=
    if flag then .sub (.const 1) (.var v) else .sub (.const 1) (.sub (.const 1) (.var v))
  let term (w1 w2 w3 : Bool) : RExpr :=
    if starConn w1 w2 w3 == π then .mul (.mul (ew 0 w1) (ew 1 w2)) (ew 2 w3) else .const 0
  .add (.add (.add (term false false false) (term false false true))
             (.add (term false true false) (term false true true)))
       (.add (.add (term true false false) (term true false true))
             (.add (term true true false) (term true true true)))

private theorem tri_eq (a b c : R) (π : TriPart) :
    triWeight a b c π = RExpr.eval (env3C a b c) (triWtExprC π) := by
  cases π <;> rfl

private theorem star_eq (a b c : R) (π : TriPart) :
    starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) π = RExpr.eval (env3C a b c) (starWtExprC π) := by
  cases π <;> rfl

theorem triWeight_sum_one (a b c : R) :
    sumTriPart (triWeight a b c) = CRing.one := by
  unfold sumTriPart
  simp only [tri_eq]
  exact RExpr.eq_of_norm (env3C a b c)
    (.add (.add (.add (.add (triWtExprC .all) (triWtExprC .e12)) (triWtExprC .e13)) (triWtExprC .e23)) (triWtExprC .none))
    (.const 1) rfl

theorem starWeight_sum_one (a' b' c' : R) :
    sumTriPart (starWeight a' b' c') = CRing.one := by
  have h1 : ∀ π, starWeight a' b' c' π =
      starWeight (CRing.one -ᵣ (CRing.one -ᵣ a')) (CRing.one -ᵣ (CRing.one -ᵣ b')) (CRing.one -ᵣ (CRing.one -ᵣ c')) π := by
    intro π
    have ha : (CRing.one -ᵣ (CRing.one -ᵣ a')) = a' := by
      let env1 : Nat → R | 0 => a' | _ => CRing.zero
      exact RExpr.eq_of_norm env1 (.sub (.const 1) (.sub (.const 1) (.var 0))) (.var 0) rfl
    have hb : (CRing.one -ᵣ (CRing.one -ᵣ b')) = b' := by
      let env1 : Nat → R | 0 => b' | _ => CRing.zero
      exact RExpr.eq_of_norm env1 (.sub (.const 1) (.sub (.const 1) (.var 0))) (.var 0) rfl
    have hc : (CRing.one -ᵣ (CRing.one -ᵣ c')) = c' := by
      let env1 : Nat → R | 0 => c' | _ => CRing.zero
      exact RExpr.eq_of_norm env1 (.sub (.const 1) (.sub (.const 1) (.var 0))) (.var 0) rfl
    rw [ha, hb, hc]
  unfold sumTriPart
  rw [h1 .all, h1 .e12, h1 .e13, h1 .e23, h1 .none]
  simp only [star_eq]
  exact RExpr.eq_of_norm (env3C (CRing.one -ᵣ a') (CRing.one -ᵣ b') (CRing.one -ᵣ c'))
    (.add (.add (.add (.add (starWtExprC .all) (starWtExprC .e12)) (starWtExprC .e13)) (starWtExprC .e23)) (starWtExprC .none))
    (.const 1) rfl

theorem triangle_star_pair_e12 (a b c : R) :
    triWeight a b c .e12 = starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) .e12 := by
  rw [tri_eq, star_eq]
  exact RExpr.eq_of_norm (env3C a b c) (triWtExprC .e12) (starWtExprC .e12) rfl

theorem triangle_star_pair_e13 (a b c : R) :
    triWeight a b c .e13 = starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) .e13 := by
  rw [tri_eq, star_eq]
  exact RExpr.eq_of_norm (env3C a b c) (triWtExprC .e13) (starWtExprC .e13) rfl

theorem triangle_star_pair_e23 (a b c : R) :
    triWeight a b c .e23 = starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) .e23 := by
  rw [tri_eq, star_eq]
  exact RExpr.eq_of_norm (env3C a b c) (triWtExprC .e23) (starWtExprC .e23) rfl

theorem triangle_star_all_sub_star (a b c : R) :
    (triWeight a b c .all -ᵣ starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) .all) =
      (-ᵣ(triCritPoly a b c)) := by
  rw [tri_eq, star_eq]
  let eTri : RExpr := .add (.sub (.sub (.sub (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 0)) (.var 1)) (.var 2)) (.const 1)
  exact RExpr.eq_of_norm (env3C a b c) (.sub (triWtExprC .all) (starWtExprC .all)) (.neg eTri) rfl

theorem triangle_star_none_sub_star (a b c : R) :
    (triWeight a b c .none -ᵣ starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) .none) =
      triCritPoly a b c := by
  rw [tri_eq, star_eq]
  let eTri : RExpr := .add (.sub (.sub (.sub (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 0)) (.var 1)) (.var 2)) (.const 1)
  exact RExpr.eq_of_norm (env3C a b c) (.sub (triWtExprC .none) (starWtExprC .none)) eTri rfl

theorem triangle_star_full_equiv (a b c : R) :
    (∀ π : TriPart, triWeight a b c π = starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) π) ↔
      triCritPoly a b c = CRing.zero := by
  constructor
  · intro h
    have hnone := h .none
    have hdiff := triangle_star_none_sub_star a b c
    rw [hnone, sub_self_r] at hdiff
    exact hdiff.symm
  · intro hcrit π
    cases π with
    | all =>
      have hdiff := triangle_star_all_sub_star a b c
      rw [hcrit, neg_zero_r] at hdiff
      exact (sub_eq_zero_iff _ _).mp hdiff
    | e12 => exact triangle_star_pair_e12 a b c
    | e13 => exact triangle_star_pair_e13 a b c
    | e23 => exact triangle_star_pair_e23 a b c
    | none =>
      have hdiff := triangle_star_none_sub_star a b c
      rw [hcrit] at hdiff
      exact (sub_eq_zero_iff _ _).mp hdiff

theorem local_triangle_star_replacement_equiv (a b c : R)
    (hcrit : triCritPoly a b c = CRing.zero) (F : TriPart → R) :
    sumTriPart (fun π => triWeight a b c π *ᵣ F π) =
      sumTriPart (fun π => starWeight (CRing.one -ᵣ a) (CRing.one -ᵣ b) (CRing.one -ᵣ c) π *ᵣ F π) := by
  have heq := (triangle_star_full_equiv a b c).mpr hcrit
  unfold sumTriPart
  dsimp only
  rw [heq .all, heq .e12, heq .e13, heq .e23, heq .none]

theorem parallel_split_preserves_weight (x1 x2 : R) (Fopen Fclosed : R) :
    let u := x1 +ᵣ x2 -ᵣ x1 *ᵣ x2
    (u *ᵣ Fopen +ᵣ (CRing.one -ᵣ u) *ᵣ Fclosed) =
      ((x1 *ᵣ x2 +ᵣ x1 *ᵣ (CRing.one -ᵣ x2) +ᵣ (CRing.one -ᵣ x1) *ᵣ x2) *ᵣ Fopen +ᵣ
       ((CRing.one -ᵣ x1) *ᵣ (CRing.one -ᵣ x2)) *ᵣ Fclosed) := by
  let env4 : Nat → R | 0 => x1 | 1 => x2 | 2 => Fopen | 3 => Fclosed | _ => CRing.zero
  let ex1 : RExpr := .var 0
  let ex2 : RExpr := .var 1
  let eFo : RExpr := .var 2
  let eFc : RExpr := .var 3
  let eu : RExpr := .sub (.add ex1 ex2) (.mul ex1 ex2)
  let e1' : RExpr := .const 1
  let lhs : RExpr := .add (.mul eu eFo) (.mul (.sub e1' eu) eFc)
  let pOpen : RExpr := .add (.add (.mul ex1 ex2) (.mul ex1 (.sub e1' ex2))) (.mul (.sub e1' ex1) ex2)
  let pClosed : RExpr := .mul (.sub e1' ex1) (.sub e1' ex2)
  let rhs : RExpr := .add (.mul pOpen eFo) (.mul pClosed eFc)
  exact RExpr.eq_of_norm env4 lhs rhs rfl

theorem series_reduce_preserves_weight (y1 y2 : R) (Fopen Fclosed : R) :
    let y := y1 *ᵣ y2
    (y *ᵣ Fopen +ᵣ (CRing.one -ᵣ y) *ᵣ Fclosed) =
      ((y1 *ᵣ y2) *ᵣ Fopen +ᵣ
       (y1 *ᵣ (CRing.one -ᵣ y2) +ᵣ (CRing.one -ᵣ y1) *ᵣ y2 +ᵣ (CRing.one -ᵣ y1) *ᵣ (CRing.one -ᵣ y2)) *ᵣ Fclosed) := by
  let env4 : Nat → R | 0 => y1 | 1 => y2 | 2 => Fopen | 3 => Fclosed | _ => CRing.zero
  let ey1 : RExpr := .var 0
  let ey2 : RExpr := .var 1
  let eFo : RExpr := .var 2
  let eFc : RExpr := .var 3
  let ey : RExpr := .mul ey1 ey2
  let e1' : RExpr := .const 1
  let lhs : RExpr := .add (.mul ey eFo) (.mul (.sub e1' ey) eFc)
  let pClosed : RExpr := .add (.add (.mul ey1 (.sub e1' ey2)) (.mul (.sub e1' ey1) ey2)) (.mul (.sub e1' ey1) (.sub e1' ey2))
  let rhs : RExpr := .add (.mul ey eFo) (.mul pClosed eFc)
  exact RExpr.eq_of_norm env4 lhs rhs rfl

end BalancingMechanism

/-! ## 6. Exact 1x1 Bow-Tie Torus Homology & Duality Identity -/

section Torus11
variable {R : Type} [CRing R]

def bitOpen (mask idx : Nat) : Bool := (mask / (2 ^ idx)) % 2 == 1

def torus11CycleRank (mask : Nat) : Nat :=
  let hasU := bitOpen mask 0
  let hasS := bitOpen mask 1
  let hasT := bitOpen mask 2
  let hasP := bitOpen mask 3
  let hasR := bitOpen mask 4
  let vU : List (Int × Int) := if hasU then [(0, 1)] else []
  let bridges : List (Int × Int) :=
    (if hasS then [(0, 0)] else []) ++
    (if hasT then [(0, 1)] else []) ++
    (if hasP then [(-1, 0)] else []) ++
    (if hasR then [(-1, 1)] else [])
  let vecs : List (Int × Int) :=
    match bridges with
    | [] => vU
    | b0 :: rest => vU ++ rest.map (fun b => (b.1 - b0.1, b.2 - b0.2))
  let nonZero := vecs.filter (fun v => v.1 != 0 || v.2 != 0)
  match nonZero with
  | [] => 0
  | v0 :: vs =>
    if vs.any (fun v => v0.1 * v.2 - v0.2 * v.1 != 0) then 2 else 1

def torus11Sign (mask : Nat) : Int :=
  match torus11CycleRank mask with
  | 2 => 1
  | 0 => -1
  | _ => 0

def torus11TermExpr (mask : Nat) : RExpr :=
  let sgn := torus11Sign mask
  if sgn == 0 then .const 0
  else
    let ew (v : Nat) (b : Bool) : RExpr := if b then .var v else .sub (.const 1) (.var v)
    let wU := ew 4 (bitOpen mask 0)
    let wS := ew 2 (bitOpen mask 1)
    let wT := ew 3 (bitOpen mask 2)
    let wP := ew 0 (bitOpen mask 3)
    let wR := ew 1 (bitOpen mask 4)
    let prod := .mul (.mul (.mul (.mul wU wS) wT) wP) wR
    if sgn == 1 then prod else .neg prod

def torus11SumExpr : Nat → RExpr
  | 0 => .const 0
  | n + 1 => .add (torus11SumExpr n) (torus11TermExpr n)

def torus11CritPoly (p r s t u : R) : R :=
  let env : Nat → R | 0 => p | 1 => r | 2 => s | 3 => t | 4 => u | _ => CRing.zero
  RExpr.eval env (torus11SumExpr 32)

theorem bowtie_1x1_torus_duality (p r s t u : R) :
    torus11CritPoly p r s t u = (-ᵣ(bowtiePoly p r s t u)) := by
  let env : Nat → R | 0 => p | 1 => r | 2 => s | 3 => t | 4 => u | _ => CRing.zero
  exact RExpr.eq_of_norm env (torus11SumExpr 32) (.neg (eB ep er es et eu)) rfl

end Torus11

/-! ## 7. Geometric Obstruction to Isoradial Embedding -/

section IsoradialObstruction

theorem bowtie_isoradial_angle_obstruction {R : Type} [CRing R]
    (θp θr θs θt θu πR : R)
    (h4 : (((θp +ᵣ θr) +ᵣ θs) +ᵣ θt) = (ofNatR 2 *ᵣ πR))
    (h6 : ((((θp +ᵣ θr) +ᵣ θs) +ᵣ θt) +ᵣ (ofNatR 2 *ᵣ θu)) = (ofNatR 4 *ᵣ πR)) :
    (ofNatR 2 *ᵣ θu) = (ofNatR 2 *ᵣ πR) := by
  rw [h4] at h6
  have h4eq22 : (ofNatR 4 : R) = (ofNatR 2 +ᵣ ofNatR 2) := ofNatR_add 2 2
  rw [h4eq22, right_distrib_r] at h6
  have hcan := congrArg (fun x => (-ᵣ(ofNatR 2 *ᵣ πR)) +ᵣ x) h6
  rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add,
      ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add] at hcan
  exact hcan

theorem split_bowtie_isoradial_angle_obstruction {R : Type} [CRing R]
    (θp θr θs θt θu1 θu2 πR : R)
    (h4 : (((θp +ᵣ θr) +ᵣ θs) +ᵣ θt) = (ofNatR 2 *ᵣ πR))
    (h8 : ((((θp +ᵣ θr) +ᵣ θs) +ᵣ θt) +ᵣ ((ofNatR 2 *ᵣ θu1) +ᵣ (ofNatR 2 *ᵣ θu2))) =
      (ofNatR 6 *ᵣ πR)) :
    ((ofNatR 2 *ᵣ θu1) +ᵣ (ofNatR 2 *ᵣ θu2)) = (ofNatR 4 *ᵣ πR) := by
  rw [h4] at h8
  have h6eq24 : (ofNatR 6 : R) = (ofNatR 2 +ᵣ ofNatR 4) := ofNatR_add 2 4
  rw [h6eq24, right_distrib_r] at h8
  have hcan := congrArg (fun x => (-ᵣ(ofNatR 2 *ᵣ πR)) +ᵣ x) h8
  rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add,
      ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add] at hcan
  exact hcan

end IsoradialObstruction

/-! ## 8. Non-Vacuity Witness: OrderedCRing Instance on Int -/

instance instOrderedCRingInt : OrderedCRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le := Int.le
  lt := Int.lt
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_antisymm := @Int.le_antisymm
  lt_iff_le_not_le := fun a b => by
    change a < b ↔ a ≤ b ∧ ¬(b ≤ a)
    omega
  add_le_add_left := fun a b c h => Int.add_le_add_left h c
  mul_nonneg := fun a b ha hb => Int.mul_nonneg ha hb
  mul_pos := fun a b ha hb => Int.mul_pos ha hb
  zero_lt_one := Int.zero_lt_one

end BowtiePercolation
