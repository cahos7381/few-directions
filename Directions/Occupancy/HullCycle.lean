module

public import Directions.Occupancy.HullOrder

/-!
# The projective order seen from any one vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

open Grid

variable {S : Finset ℂ} {a p u v x y z : ℂ} {i j k : ℕ}

def Forward {α : Type} [LT α] (x y z : α) :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

theorem between (x y z : ℝ) (ht : 0 < (y-x)*(z-y)*(z-x)) : Forward x y z := by
  unfold Forward
  rcases mul_pos_iff.mp ht with ⟨h,g⟩|⟨h,g⟩
  · rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨sub_pos.mp h₁,sub_pos.mp h₂⟩
    linarith
  rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)

theorem ratio (h : p.re ≠ x.re) :
    slope p x = (x.im-p.im)/(x.re-p.re) :=
  chart_slope (show (x-p).re ≠ 0 from sub_ne_zero.mpr h.symm)

theorem turn_ratio (hx : p.re ≠ x.re) (hy : p.re ≠ y.re) :
    turn p x y = (x.re-p.re)*(y.re-p.re)*(slope p y-slope p x) := by
  rw [ratio hx,ratio hy]
  have ha := sub_ne_zero.mpr hx.symm
  have hb := sub_ne_zero.mpr hy.symm
  field_simp
  simp only [turn,det,sub_re,sub_im]
  ring

theorem forward (hx : p.re ≠ x.re) (hy : p.re ≠ y.re) (hz : p.re ≠ z.re)
    (h : 0 < turn p x y * turn p y z * turn p x z) :
    Forward (slope p x) (slope p y) (slope p z) := by
  rw [turn_ratio hx hy,turn_ratio hy hz,turn_ratio hx hz] at h
  apply between
  apply pos_of_mul_pos_right _ (sq_nonneg ((x.re-p.re)*(y.re-p.re)*(z.re-p.re)))
  convert h using 1
  ring

theorem parallel (hp : p.re ≠ x.re) (hu : u.re ≠ y.re) (he : slope p x = slope u y) :
    det (p-x) (u-y) = 0 := by
  rw [ratio hp,ratio hu,div_eq_div_iff (sub_ne_zero.mpr hp.symm) (sub_ne_zero.mpr hu.symm)] at he
  simp only [det,sub_re,sub_im]
  linarith

namespace Polygon

variable (a : Polygon S)

def number (p : ℂ) (i : ℕ) := Grid.rank (slopeSet S) (slope p (a.v i))

theorem slope_here (hp : p ∈ S) (hi : i < S.card) (hn : p ≠ a.v i) :
    slope p (a.v i) ∈ slopeSet S :=
  mem_image_of_mem chart (code_sub_mem (a.mem _ hi) hp hn.symm)

theorem number_lt (hp : p ∈ S) (hi : i < S.card) (hn : p ≠ a.v i) :
    a.number p i < (slopeSet S).card := rank_lt (a.slope_here hp hi hn)

theorem proj (hp : p ∈ S) (hi : i < S.card) (hn : p ≠ a.v i) :
    p.re ≠ (a.v i).re := fun h => hn (a.sep hp (a.mem _ hi) h)

theorem signs (hp : p ∈ S) (hij : i < j) (hjk : j < k) (hk : k < S.card)
    (hi' : p ≠ a.v i) (hj' : p ≠ a.v j) (hk' : p ≠ a.v k) :
    0 < turn p (a.v i) (a.v j) * turn p (a.v j) (a.v k) * turn p (a.v i) (a.v k) := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (a.all.symm.subset hp)
  rw [mem_range] at hl
  have hli : l ≠ i := fun h => hi' (congrArg a.v h)
  have hlj : l ≠ j := fun h => hj' (congrArg a.v h)
  have hlk : l ≠ k := fun h => hk' (congrArg a.v h)
  have ht {r s t} (h₁ : s < t) (h₂ : t < r) (hr : r < S.card) :
      0 < turn (a.v r) (a.v s) (a.v t) := by rw [cycle];exact a.oriented _ _ _ h₁ h₂ hr
  have hd {r s t} (h₁ : s < r) (h₂ : r < t) (ht' : t < S.card) :
      turn (a.v r) (a.v s) (a.v t) < 0 := by
    rw [swap,neg_lt_zero]
    rw [cycle,cycle (a.v t)]
    exact a.oriented _ _ _ h₁ h₂ ht'
  rcases lt_or_gt_of_ne hli with h|h
  · exact mul_pos (mul_pos (a.oriented _ _ _ h hij (by omega))
      (a.oriented _ _ _ (by omega) hjk hk)) (a.oriented _ _ _ h (by omega) hk)
  rcases lt_or_gt_of_ne hlj with hh|hh
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hd h hh (by omega))
      (a.oriented _ _ _ hh hjk hk)) (hd h (by omega) hk)
  rcases lt_or_gt_of_ne hlk with he|he
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (ht hij hh hl)
      (hd hh he hk)) (hd h he hk)
  exact mul_pos (mul_pos (ht hij hh hl) (ht hjk he hl)) (ht (by omega) he hl)

theorem orderly (hp : p ∈ S) (hij : i < j) (hjk : j < k) (hk : k < S.card)
    (hi' : p ≠ a.v i) (hj' : p ≠ a.v j) (hk' : p ≠ a.v k) :
    Forward (a.number p i) (a.number p j) (a.number p k) := by
  have hh := forward (a.proj hp (by omega) hi') (a.proj hp (by omega) hj') (a.proj hp hk hk')
    (a.signs hp hij hjk hk hi' hj' hk')
  have hi := a.slope_here hp (by omega) hi'
  have hj := a.slope_here hp (by omega) hj'
  have hk := a.slope_here hp hk hk'
  rcases hh with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · exact Or.inl ⟨rank_strict hi h,rank_strict hj g⟩
  · exact Or.inr (Or.inl ⟨rank_strict hj h,rank_strict hk g⟩)
  exact Or.inr (Or.inr ⟨rank_strict hk h,rank_strict hi g⟩)

end Polygon

end Corners

end Directions
