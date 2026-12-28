module

public import Directions.Classification.Escape28Weak
public import Directions.Reduction.BandGapMetric
public import Directions.Occupancy.Chart

/-!
# Separating chord slopes using disjoint nonvertical direction windows
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {X Y : Finset ℂ} {u v : ℂ} {R s t z : ℝ}

def coneTest (u : ℂ) (R s : ℝ) := 4*(u.re*s-u.im)^2 - R^2*(1+s^2)

theorem cone_iff (hu : ‖u‖ = 1) (hr : 0 ≤ R) :
    dist (code u) (wrap s) ≤ R ↔ coneTest u R s ≤ 0 := by
  rw [wrap,det_code hu (axis_ne s),div_le_iff₀ (norm_pos_iff.mpr (axis_ne s)),
    ← sq_le_sq₀ (by positivity) (by positivity)]
  rw [mul_pow,mul_pow,sq_abs,← normSq_eq_norm_sq]
  simp only [coneTest,det,axis_re,axis_im,normSq_apply]
  constructor <;> intro hh <;> linarith

theorem cone_middle (hu : ‖u‖ = 1) (hr : 0 ≤ R) (hn : R < dist (code u) (code I))
    (h₁ : dist (code u) (wrap s) ≤ R) (h₂ : dist (code u) (wrap t) ≤ R)
    (hs : s ≤ z) (ht : z ≤ t) : dist (code u) (wrap z) ≤ R := by
  rw [det_code hu I_ne_zero,norm_I,det,I_im,I_re,mul_one,mul_zero,sub_zero,div_one] at hn
  have hc : 0 ≤ 4*u.re^2-R^2 := by
    have hv := (sq_le_sq₀ hr (by positivity)).mpr hn.le
    rw [mul_pow,sq_abs] at hv
    linarith
  have ha := (cone_iff hu hr).mp h₁
  have hb := (cone_iff hu hr).mp h₂
  rw [cone_iff hu hr]
  rcases (hs.trans ht).eq_or_lt with he|he
  · rwa [show z = s from le_antisymm (ht.trans he.ge) hs]
  have hi : (t-s)*coneTest u R z = (t-z)*coneTest u R s + (z-s)*coneTest u R t -
      (4*u.re^2-R^2)*(z-s)*(t-z)*(t-s) := by unfold coneTest; ring
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr he)
  rw [hi]
  have h₃ := sub_nonneg.mpr hs
  have h₄ := sub_nonneg.mpr ht
  have h₅ := sub_nonneg.mpr he.le
  exact sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₄ ha)
    (mul_nonpos_of_nonneg_of_nonpos h₃ hb)).trans (by positivity))

def chords (X : Finset ℂ) :=
  ((X ×ˢ X).filter fun e => e.1.re < e.2.re).image
    (fun e => (e.2-e.1).im / (e.2-e.1).re)

def Cone (X : Finset ℂ) (u : ℂ) (R : ℝ) :=
  ∀ p ∈ X, ∀ q ∈ X, p.re < q.re → dist (code u) (code (q-p)) ≤ R

theorem Cone.chord (h : Cone X u R) (hs : s ∈ chords X) :
    dist (code u) (wrap s) ≤ R := by
  obtain ⟨⟨p,q⟩,h',rfl⟩ := mem_image.mp hs
  obtain ⟨hpq,hlt⟩ := mem_filter.mp h'
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have hd : (q-p).re ≠ 0 := by rw [sub_re]; exact sub_ne_zero.mpr hlt.ne'
  rw [wrap_slope hd]
  exact h _ hp _ hq hlt

theorem Apart.symm (h : Apart X Y) : Apart Y X := by
  rcases h with ⟨a,b,h⟩|⟨a,b,h₁,h₂⟩
  · refine Or.inl ⟨-a,-b,?_⟩
    intro p hp q hq
    rw [neg_coord,neg_coord,neg_lt_neg_iff]
    exact h _ hq _ hp
  · exact Or.inr ⟨-a,-b,h₂,by simpa only [neg_neg] using h₁⟩

theorem apart_of_order (h : ∀ s ∈ chords X, ∀ t ∈ chords Y, s < t) : Apart X Y := by
  obtain ⟨r,hl,hu⟩ := Wiring.separating_real _ _ h
  refine Or.inr ⟨r,-1,?_,?_⟩
  · intro p hp q hq hlt
    have hc := hl _ (mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hlt⟩,rfl⟩)
    simp only [sub_re,sub_im,div_lt_iff₀ (sub_pos.mpr hlt)] at hc
    unfold coord
    linarith
  · intro p hp q hq hlt
    have hc := hu _ (mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hlt⟩,rfl⟩)
    simp only [sub_re,sub_im,lt_div_iff₀ (sub_pos.mpr hlt)] at hc
    unfold coord
    linarith

theorem apart_of_cones (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 ≤ R)
    (hn : R < dist (code u) (code I)) (hm : R < dist (code v) (code I))
    (hsep : 2*R < dist (code u) (code v)) (hx : Cone X u R) (hy : Cone Y v R) :
    Apart X Y := by
  have hd (s : ℝ) (hs : dist (code u) (wrap s) ≤ R)
      (ht : dist (code v) (wrap s) ≤ R) : False := by
    rw [dist_comm] at ht
    linarith [dist_triangle (code u) (wrap s) (code v)]
  by_cases h : ∀ s ∈ chords X, ∀ t ∈ chords Y, s < t
  · exact apart_of_order h
  push Not at h
  obtain ⟨s,hs,t,ht,hst⟩ := h
  apply Apart.symm
  apply apart_of_order
  intro y hy' x hx'
  by_contra! hxy
  rcases le_total t x with h₁|h₁
  · exact hd x (hx.chord hx') (cone_middle hv hr hm (hy.chord ht) (hy.chord hy') h₁ hxy)
  · exact hd t (cone_middle hu hr hn (hx.chord hx') (hx.chord hs) h₁ hst) (hy.chord ht)

end Directions.BandGap.Escape28
