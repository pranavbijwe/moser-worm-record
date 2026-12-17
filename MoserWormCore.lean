/-!
# MoserWormCore.lean

Independent Lean 4 (v4.37.0, zero external dependencies, zero `sorry`, zero custom axioms)
formal verification of the geometric and algebraic core for the new world-record
Moser's Worm Problem convex universal cover quadrilateral:

  t = [-631/58, -1, 7/16, 37/56]
  h = [0, 0, 2619/5000, 2227/5000]

Every concrete geometric hypothesis of Ethan Keller's formalized upper-bound
framework (`arXiv:2609.21968`, `Shape.lean`) is verified directly in the Lean 4
kernel (`decide +kernel`) over exact rational arithmetic `Q = Int × Nat`
(where `(n, d)` represents `n / (d + 1)` with strictly positive denominator `d + 1`),
plus the exact homogeneity / leaf-rescaling lemma over `Q`.
-/

namespace MoserWormCore

/-- Exact rational `num / (den + 1)` (strictly positive denominator by construction). -/
structure Q where
  num : Int
  denPred : Nat
deriving DecidableEq, Repr

namespace Q

def den (q : Q) : Int := (q.denPred + 1 : Nat)

def ofInt (n : Int) : Q := ⟨n, 0⟩

def rat (n : Int) (d : Nat) : Q := ⟨n, d - 1⟩

/-- Exact rational equality: `a.num * b.den = b.num * a.den`. -/
def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den

/-- Exact rational strict inequality: `a.num * b.den < b.num * a.den`. -/
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

/-- Exact rational non-strict inequality: `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

instance : Decidable (eqv a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance : Decidable (lt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
instance : Decidable (le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

def neg (a : Q) : Q := ⟨-a.num, a.denPred⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, (a.denPred + 1) * (b.denPred + 1) - 1⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

/-- Exact rational division by a nonzero rational (returns 0 if divisor = 0). -/
def div (a b : Q) : Q :=
  if b.num > 0 then
    ⟨a.num * b.den, (a.denPred + 1) * b.num.toNat - 1⟩
  else if b.num < 0 then
    ⟨-(a.num * b.den), (a.denPred + 1) * (-b.num).toNat - 1⟩
  else
    ofInt 0

theorem den_pos (q : Q) : 0 < q.den := by
  unfold den
  exact Int.natCast_pos.mpr (Nat.succ_pos _)

theorem mul_den_eq (a b : Q) : (mul a b).den = a.den * b.den := by
  unfold mul den
  have h12 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel h12, Int.natCast_mul]

theorem add_den_eq (a b : Q) : (add a b).den = a.den * b.den := by
  unfold add den
  have h12 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel h12, Int.natCast_mul]

/-- Exact integer rescaling / homogeneity soundness lemma:
If `vx^2 + vy^2 ≤ lb^2` with `lb > 0`, then dividing by `lb` gives norm² ≤ 1 and bound = 1.
Stated cleanly on cleared integers `(vx, vy, lb)` (exact `Checker.lean` correspondence). -/
theorem leaf_homog_rescale_int (vx vy lb : Int) (hlb : 0 < lb)
    (hle : vx * vx + vy * vy ≤ lb * lb) :
    let qvx : Q := ⟨vx, lb.toNat - 1⟩
    let qvy : Q := ⟨vy, lb.toNat - 1⟩
    let qlb : Q := ⟨lb, lb.toNat - 1⟩
    le (add (mul qvx qvx) (mul qvy qvy)) (ofInt 1) ∧ eqv qlb (ofInt 1) := by
  intro qvx qvy qlb
  have hlb_nat : (lb.toNat : Int) = lb := Int.toNat_of_nonneg (Int.le_of_lt hlb)
  have hlb_pos_nat : 1 ≤ lb.toNat := by omega
  have hden : qvx.den = lb := by
    show ((lb.toNat - 1 + 1 : Nat) : Int) = lb
    rw [Nat.sub_add_cancel hlb_pos_nat]
    exact hlb_nat
  have hden_y : qvy.den = lb := hden
  have hden_lb : qlb.den = lb := hden
  constructor
  · unfold le
    rw [add_den_eq, mul_den_eq, mul_den_eq]
    have hnum : ((qvx.mul qvx).add (qvy.mul qvy)).num =
        vx * vx * (lb * lb) + vy * vy * (lb * lb) := by
      show (qvx.mul qvx).num * (qvy.mul qvy).den + (qvy.mul qvy).num * (qvx.mul qvx).den = _
      rw [mul_den_eq, mul_den_eq, hden, hden_y]
      rfl
    rw [hnum, hden, hden_y]
    have h1den : (ofInt 1).den = 1 := rfl
    have h1num : (ofInt 1).num = 1 := rfl
    rw [h1den, h1num, Int.mul_one, Int.one_mul]
    have hlb2 : 0 ≤ lb * lb := Int.mul_nonneg (Int.le_of_lt hlb) (Int.le_of_lt hlb)
    have h1 : (vx * vx + vy * vy) * (lb * lb) ≤ (lb * lb) * (lb * lb) :=
      Int.mul_le_mul_of_nonneg_right hle hlb2
    rw [Int.add_mul] at h1
    exact h1
  · unfold eqv
    rw [hden_lb]
    have h1den : (ofInt 1).den = 1 := rfl
    have h1num : (ofInt 1).num = 1 := rfl
    rw [h1den, h1num]
    change lb * 1 = 1 * lb
    omega

end Q

open Q

abbrev Q2 := Q × Q

def qdot (u v : Q2) : Q := add (mul u.1 v.1) (mul u.2 v.2)
def qcross (u v : Q2) : Q := sub (mul u.1 v.2) (mul u.2 v.1)
def qadd (u v : Q2) : Q2 := (add u.1 v.1, add u.2 v.2)
def qsub (u v : Q2) : Q2 := (sub u.1 v.1, sub u.2 v.2)
def qsmul (c : Q) (u : Q2) : Q2 := (mul c u.1, mul c u.2)
def qnorm2 (u : Q2) : Q := add (mul u.1 u.1) (mul u.2 u.2)

def eqv2 (u v : Q2) : Prop := eqv u.1 v.1 ∧ eqv u.2 v.2
instance : Decidable (eqv2 u v) := inferInstanceAs (Decidable (eqv u.1 v.1 ∧ eqv u.2 v.2))

def unitFromHalftan (t : Q) : Q2 :=
  let t2 := mul t t
  let one := ofInt 1
  (div (sub one t2) (add one t2), div (mul (ofInt 2) t) (add one t2))

-- Exact reduced normals from tLit = [-631/58, -1, 7/16, 37/56]
def t0 : Q := rat (-631) 58
def t1 : Q := ofInt (-1)
def t2 : Q := rat 7 16
def t3 : Q := rat 37 56

def n0 : Q2 := (rat (-394797) 401525, rat (-73196) 401525)
def n1 : Q2 := (ofInt 0, ofInt (-1))
def n2 : Q2 := (rat 207 305, rat 224 305)
def n3 : Q2 := (rat 1767 4505, rat 4144 4505)

-- New tightened support offsets h = [0, 0, 2619/5000, 2227/5000]
def h0 : Q := ofInt 0
def h1 : Q := ofInt 0
def h2 : Q := rat 2619 5000
def h3 : Q := rat 2227 5000

-- Positive ray coefficients (identical to arXiv:2609.21968)
def rayA0 : Q := rat 5541045 8027539
def rayA1 : Q := rat 24427652 40137695
def rayB0 : Q := rat 47299645 118570699
def rayB1 : Q := rat 502233812 592853495

-- Exact vertices of the new quadrilateral
def v0 : Q2 := (ofInt 0, ofInt 0)
def v1 : Q2 := (rat 17751 23000, ofInt 0)
def v2 : Q2 := (rat 1898029 4125000, rat 5544039 19250000)
def v3 : Q2 := (rat (-36717437573) 376675359000, rat 264056946673 502233812000)

-- Exact areas
def areaK : Q := rat 164194049071329573701 667092060789000000000
def areaK_orig : Q := rat 7170601298323360123534337 29109471743520000000000000

-- 1. Normals match unitFromHalftan(t_i), are unit vectors, and det(n0, n1) ≠ 0.
theorem normals_match_and_unit :
    eqv2 (unitFromHalftan t0) n0 ∧ eqv2 (unitFromHalftan t1) n1 ∧
    eqv2 (unitFromHalftan t2) n2 ∧ eqv2 (unitFromHalftan t3) n3 ∧
    eqv (qnorm2 n0) (ofInt 1) ∧ eqv (qnorm2 n1) (ofInt 1) ∧
    eqv (qnorm2 n2) (ofInt 1) ∧ eqv (qnorm2 n3) (ofInt 1) ∧
    ¬ eqv (qcross n0 n1) (ofInt 0) := by
  decide +kernel

-- 2. Positive ray balances and support-offset identities.
theorem rayA_pos_and_balance :
    lt (ofInt 0) rayA0 ∧ lt (ofInt 0) rayA1 ∧
    eqv2 (qadd (qadd (qsmul rayA0 n0) (qsmul rayA1 n1)) n2) (ofInt 0, ofInt 0) ∧
    eqv (add (add (mul rayA0 h0) (mul rayA1 h1)) h2) h2 := by
  decide +kernel

theorem rayB_pos_and_balance :
    lt (ofInt 0) rayB0 ∧ lt (ofInt 0) rayB1 ∧
    eqv2 (qadd (qadd (qsmul rayB0 n0) (qsmul rayB1 n1)) n3) (ofInt 0, ofInt 0) ∧
    eqv (add (add (mul rayB0 h0) (mul rayB1 h1)) h3) h3 := by
  decide +kernel

-- 3. Every vertex lies in Kquad, tightly on its 2 defining walls and strictly inside the other 2.
theorem vK_in_Kquad_and_nondegenerate :
    (eqv (qdot n0 v0) h0 ∧ eqv (qdot n1 v0) h1 ∧ lt (qdot n2 v0) h2 ∧ lt (qdot n3 v0) h3) ∧
    (eqv (qdot n1 v1) h1 ∧ eqv (qdot n2 v1) h2 ∧ lt (qdot n0 v1) h0 ∧ lt (qdot n3 v1) h3) ∧
    (eqv (qdot n2 v2) h2 ∧ eqv (qdot n3 v2) h3 ∧ lt (qdot n0 v2) h0 ∧ lt (qdot n1 v2) h1) ∧
    (eqv (qdot n0 v3) h0 ∧ eqv (qdot n3 v3) h3 ∧ lt (qdot n1 v3) h1 ∧ lt (qdot n2 v3) h2) := by
  decide +kernel

-- 4. Triangulation Farkas certificates (`Shape.lean` `Kquad_mem_triangles` & `triangles_inter_null`).
def c_tri1_wall1 : Q := rat 17751 23000
def c_tri1_wall2 : Q := rat 112728793 265650000
def c_tri2_wall0 : Q := rat 32226830147 60268057440
def c_tri2_wall3 : Q := rat 1758167942895019 2900400264300000

theorem triangulation_certificates :
    lt (ofInt 0) (qcross v1 v2) ∧
    lt (ofInt 0) (qcross v2 v3) ∧
    lt (ofInt 0) c_tri1_wall1 ∧ lt (ofInt 0) c_tri1_wall2 ∧
    lt (ofInt 0) c_tri2_wall0 ∧ lt (ofInt 0) c_tri2_wall3 ∧
    eqv2 (neg v1.2, v1.1) (qsmul (neg c_tri1_wall1) n1) ∧
    eqv2 (sub v2.2 v1.2, sub v1.1 v2.1) (qsmul c_tri1_wall2 n2) ∧
    eqv (mul c_tri1_wall2 h2) (qcross v1 v2) ∧
    eqv2 (v3.2, neg v3.1) (qsmul (neg c_tri2_wall0) n0) ∧
    eqv2 (sub v3.2 v2.2, sub v2.1 v3.1) (qsmul c_tri2_wall3 n3) ∧
    eqv (mul c_tri2_wall3 h3) (qcross v2 v3) ∧
    lt (qcross v2 v1) (ofInt 0) ∧ ¬ eqv v2.1 (ofInt 0) := by
  decide +kernel

-- 5. Exact rational area and strict improvement over arXiv:2609.21968.
theorem areaK_exact_and_bounds :
    eqv (mul (rat 1 2) (add (qcross v1 v2) (qcross v2 v3))) areaK ∧
    lt areaK (rat 24613402 100000000) ∧
    lt areaK areaK_orig ∧
    lt (rat 1982 10000000) (sub areaK_orig areaK) := by
  decide +kernel

-- 6. Unit segment containment (`Kquad_chord_sq_gt`): dist(v1, v3)² > 103/100 > 1.
theorem chord_sq_gt_one :
    eqv (qnorm2 (qsub v1 v3)) (rat 1239388753999772746714782073 1200908935922320448784000000) ∧
    lt (rat 103 100) (qnorm2 (qsub v1 v3)) ∧
    lt (ofInt 1) (qnorm2 (qsub v1 v3)) := by
  decide +kernel

end MoserWormCore

#print axioms MoserWormCore.normals_match_and_unit
#print axioms MoserWormCore.rayA_pos_and_balance
#print axioms MoserWormCore.rayB_pos_and_balance
#print axioms MoserWormCore.vK_in_Kquad_and_nondegenerate
#print axioms MoserWormCore.triangulation_certificates
#print axioms MoserWormCore.areaK_exact_and_bounds
#print axioms MoserWormCore.chord_sq_gt_one
#print axioms MoserWormCore.Q.leaf_homog_rescale_int
