/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.RepairField
public import Power31.Injective.RepairExact

/-!
# Three collinear points in a calibrated family have an exact algebraic ratio
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity Chart normV normU crossRatio)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}


variable {M : ℝ} {r s z : J} {U : I → α → ℝ} {T : J → α → ℝ}

/-- One side of a collinear triple and a point off its line. -/
private theorem side {A B O X Y Z c x y : ℝ}
    (he : X-Y=c*(A-B)) (h₁ : X-Z=x*(A-O)) (h₂ : Y-Z=y*(B-O)) :
    (B-A)*(c-y) = (A-O)*(y-x) := by
  linear_combination he - h₁ + h₂

private theorem separate {A B O X Y Z c x y : ℝ}
    (he : X-Y=c*(A-B)) (h₁ : X-Z=x*(A-O)) (h₂ : Y-Z=y*(B-O))
    (hc : x ≠ c) (hb : B ≠ A) (ha : A ≠ O) : x ≠ y ∧ c ≠ y := by
  have e := side he h₁ h₂
  constructor
  · intro h
    rw [←h,sub_self,mul_zero] at e
    exact mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc.symm) e
  intro h
  rw [←h,sub_self,mul_zero] at e
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hc.symm) e.symm

private theorem ratio {A B C O X Y W Z c x y z : ℝ}
    (he : X-Y=c*(A-B)) (hf : X-W=c*(A-C))
    (h₁ : X-Z=x*(A-O)) (h₂ : Y-Z=y*(B-O)) (h₃ : W-Z=z*(C-O))
    (hxy : x ≠ y) (hcz : c ≠ z) :
    C-A = crossRatio x c z y * (B-A) := by
  rw [crossRatio,div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hcz))).mpr
  linear_combination (x-y)*side hf h₁ h₃ - (x-z)*side he h₁ h₂

variable {c o : I}

theorem Drawing.ratio_data (h : Drawing l v u t E V U T)
    (hf : Repair v u t E W M)
    (hpair : ∀ ⦃i j⦄, i ≠ j → ∃ k, E i j k) (hab : E a b k) (hac : E a c k) :
    ∃ o : I, ∃ x y z : J, E a o x ∧ E b o y ∧ E c o z ∧ Triple t x k y ∧ t k ≠ t z := by
  have hw : ∃ o x, E a o x ∧ t x ≠ t k := by
    obtain ⟨_,_,_,_,hP⟩ := hf.cover a b c
    obtain ⟨i,_,j,_,x,_,y,_,hi,hj,hne⟩ := hP a (by simp)
    by_cases hx : t x = t k
    · exact ⟨j,y,hj,hne.symm.trans_eq hx⟩
    exact ⟨i,x,hi,hx⟩
  obtain ⟨o,x,ho,hx⟩ := hw
  have ne {i} (hi : E a i k) : i ≠ o := by
    intro h'
    subst i
    exact hx ((hf.secant h.inj h.eq ho).symm.trans (hf.secant h.inj h.eq hi))
  obtain ⟨y,hy⟩ := hpair (ne hab)
  obtain ⟨z,hz⟩ := hpair (ne hac)
  have hb := separate (h.eq _ _ _ hab) (h.eq _ _ _ ho) (h.eq _ _ _ hy)
    hx (h.inj.ne (hf.apart hab).symm) (h.inj.ne (hf.apart ho))
  have hc := separate (h.eq _ _ _ hac) (h.eq _ _ _ ho) (h.eq _ _ _ hz)
    hx (h.inj.ne (hf.apart hac).symm) (h.inj.ne (hf.apart ho))
  exact ⟨o,x,y,z,ho,hy,hz,⟨hx,hb.1,hb.2⟩,hc.2⟩

theorem Drawing.read_ratio (h : Drawing l v u t E V U T)
    {C : Change α} (hC : C.Small l) (hs : ∀ j, ∀ᶠ n in l, C.slopes T j n = t j)
    {x y : J} (hab : E a b k) (hac : E a c k)
    (ha : E a o x) (hb : E b o y) (hc : E c o z) (ht : Triple t x k y) (hz : t k ≠ t z) :
    ∀ᶠ n in l, V c n-V a n = crossRatio (t x) (t k) (t z) (t y) * (V b n-V a n) := by
  have hh := hC.drawing h
  filter_upwards [hs k,hs x,hs y,hs z,hh.realize _ _ _ hab,hh.realize _ _ _ hac,
    hh.realize _ _ _ ha,hh.realize _ _ _ hb,hh.realize _ _ _ hc,
    h.realize _ _ _ hab,h.realize _ _ _ hac,(hC.base (h.tendT k)).eventually_ne one_ne_zero]
      with n ek ex ey ez he hf h₁ h₂ h₃ h₄ h₅ hn
  rw [ek] at he hf
  rw [ex] at h₁
  rw [ey] at h₂
  rw [ez] at h₃
  have hr := ratio he hf h₁ h₂ h₃ ht.rz hz
  unfold Change.first at hr
  apply mul_left_cancel₀ hn
  linear_combination hr + C.b n * h₅ -
    crossRatio (t x) (t k) (t z) (t y) * C.b n * h₄

theorem Drawing.forced_ratio (h : Drawing l v u t E V U T)
    (hf : Repair v u t E W M)
    (hpair : ∀ ⦃i j⦄, i ≠ j → ∃ k, E i j k) (hr : ClockRigidity v t E)
    (hab : E a b k) (hac : E a c k) (hbc : b ≠ c) :
    ∃ r : ℝ, IsAlgebraic ℚ r ∧ r ≠ 0 ∧ r ≠ 1 ∧
      ∀ᶠ n in l, V c n-V a n = r * (V b n-V a n) := by
  obtain ⟨o,x,y,z,ha,hb,hc,ht,hz⟩ := h.ratio_data hf hpair hab hac
  have hne := hf.apart hab
  have he := ratio (h.eq _ _ _ hab) (h.eq _ _ _ hac) (h.eq _ _ _ ha)
    (h.eq _ _ _ hb) (h.eq _ _ _ hc) ht.rz hz
  obtain ⟨C,hC,hs⟩ := h.repair_labels hf hne hr ht
  refine ⟨_,hf.algebraic h.inj h.eq hne hr x k z y,?_,?_,
    h.read_ratio hC hs hab hac ha hb hc ht hz⟩
  · intro h₀
    rw [h₀,zero_mul] at he
    exact h.inj.ne (hf.apart hac).symm (sub_eq_zero.mp he)
  intro h₁
  rw [h₁,one_mul] at he
  exact h.inj.ne hbc.symm (sub_left_inj.mp he)

end Directions.BandGap.Lift.Exact
