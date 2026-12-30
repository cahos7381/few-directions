module

public import Lift30.Flows.AnchorBoxes

/-! # Normalizing formal perturbations and controlling two intersecting lines

Positions have already been divided by the length scale. The velocity
mark is multiplied by that scale, so the edge error stays unscaled.
-/

@[expose] public section

noncomputable section
namespace Lift30

variable {I : Type*}

def gaugeA (v A : I → ℝ) (p q i : I) : ℝ :=
  A i - A p - (A q-A p)/(v q-v p)*(v i-v p)

def gaugeB (v y A B : I → ℝ) (p q i : I) : ℝ :=
  B i - B p - (A q-A p)/(v q-v p)*(y i-y p)

def markEdge (v y A B : I → ℝ) (i j : I) : ℝ :=
  B i - B j - secTime v y i j * (A i-A j)

def MarkBound (A B : I → ℝ) (L : ℝ) (i : I) : Prop :=
  |A i| ≤ L ∧ |B i| ≤ L

def EdgeBound (v y A B : I → ℝ) (H : ℝ) (i j : I) : Prop :=
  |markEdge v y A B i j| ≤ 2*H

variable {v y A B : I → ℝ} {i j p q a b : I} {H L η : ℝ}

theorem gauge_left (v y A B : I → ℝ) (p q : I) :
    gaugeA v A p q p = 0 ∧ gaugeB v y A B p q p = 0 := by
  simp [gaugeA,gaugeB]

theorem gauge_right (A : I → ℝ) (hpq : v p ≠ v q) :
    gaugeA v A p q q = 0 := by
  unfold gaugeA
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm),sub_self]

theorem markEdge_gauge (hv : Function.Injective v) (y A B : I → ℝ) (p q i j : I) :
    markEdge v y (gaugeA v A p q) (gaugeB v y A B p q) i j = markEdge v y A B i j := by
  unfold markEdge gaugeA gaugeB
  have he := congrArg (fun z => (A q-A p)/(v q-v p)*z) (secTime_eq hv y i j)
  linarith only [he]

theorem EdgeBound.gauge (hv : Function.Injective v) (h : EdgeBound v y A B H i j)
    (p q : I) :
    EdgeBound v y (gaugeA v A p q) (gaugeB v y A B p q) H i j := by
  unfold EdgeBound
  rwa [markEdge_gauge hv]

theorem EdgeBound.symm (h : EdgeBound v y A B H i j) : EdgeBound v y A B H j i := by
  have he : markEdge v y A B j i = -markEdge v y A B i j := by
    unfold markEdge
    rw [secTime_symm v y j i]
    ring
  unfold EdgeBound
  rwa [he,abs_neg]

private theorem affine_cancel (v A : I → ℝ) (a b p q : I) (hpq : v p ≠ v q) :
    (gaugeA v A a b q-gaugeA v A a b p)/(v q-v p) =
      (A q-A p)/(v q-v p) - (A b-A a)/(v b-v a) := by
  apply (div_eq_iff (sub_ne_zero.mpr hpq.symm)).mpr
  unfold gaugeA
  rw [sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm)]
  ring

theorem gauge_rebase (y A B : I → ℝ) (a b i : I) (hpq : v p ≠ v q) :
    gaugeA v (gaugeA v A a b) p q i = gaugeA v A p q i ∧
    gaugeB v y (gaugeA v A a b) (gaugeB v y A B a b) p q i = gaugeB v y A B p q i := by
  constructor
  · rw [gaugeA,affine_cancel v A a b p q hpq]
    unfold gaugeA
    ring
  · rw [gaugeB,affine_cancel v A a b p q hpq]
    unfold gaugeB
    ring

theorem gap_div_bound {x d C : ℝ} (hη : 0 < η) (hgap : η ≤ |d|) (hx : |x| ≤ C) :
    |x/d| ≤ C/η := by
  rw [abs_div]
  exact div_le_div₀ ((abs_nonneg _).trans hx) hx hη hgap

theorem gauge_mark_bound (hL : 0 ≤ L) (hη : 0 < η) (hpq : η ≤ |v q-v p|)
    (hp : MarkBound A B L p) (hq : MarkBound A B L q) (hi : MarkBound A B L i)
    (hv : |v i-v p| ≤ 2) (hy : |y i-y p| ≤ 2) :
    MarkBound (gaugeA v A p q) (gaugeB v y A B p q) ((2+4/η)*L) i := by
  have hc := gap_div_bound hη hpq ((abs_sub _ _).trans (add_le_add hq.1 hp.1))
  have aux : ∀ z x, |z| ≤ L+L → |x| ≤ 2 →
      |z - (A q-A p)/(v q-v p)*x| ≤ (2+4/η)*L := by
    intro z x hz hx
    calc
      _ ≤ |z| + |(A q-A p)/(v q-v p)*x| := abs_sub _ _
      _ ≤ L+L + ((L+L)/η)*2 := by
        rw [abs_mul]
        exact add_le_add hz (mul_le_mul hc hx (abs_nonneg _) (by positivity))
      _ = (2+4/η)*L := by ring
  exact ⟨aux _ _ ((abs_sub _ _).trans (add_le_add hi.1 hp.1)) hv,
    aux _ _ ((abs_sub _ _).trans (add_le_add hi.2 hp.2)) hy⟩

theorem gauge_fixed_bound (hL : 0 ≤ L) (hη : 0 < η) (hpq : η ≤ |v q-v p|)
    (hp : MarkBound (gaugeA v A a b) (gaugeB v y A B a b) L p)
    (hq : MarkBound (gaugeA v A a b) (gaugeB v y A B a b) L q)
    (hi : MarkBound (gaugeA v A a b) (gaugeB v y A B a b) L i)
    (hv : |v i-v p| ≤ 2) (hy : |y i-y p| ≤ 2) :
    MarkBound (gaugeA v A p q) (gaugeB v y A B p q) ((2+4/η)*L) i := by
  have h := gauge_mark_bound hL hη hpq hp hq hi hv hy
  have he := gauge_rebase y A B a b i (sub_ne_zero.mp (abs_pos.mp (hη.trans_le hpq))).symm
  unfold MarkBound at h
  rwa [he.1,he.2] at h

end Lift30
