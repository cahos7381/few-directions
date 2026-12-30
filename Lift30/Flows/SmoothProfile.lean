module

public import Lift30.Thresholds.WindowMoments

/-! # A continuous profile from sorted spatial samples

Use a physical hat weight and divide by the weighted velocity second
moment. No conversion between the current particle rank and its measured
position is needed. A single nonzero velocity in the projected support
ensures that the limiting denominator is uniformly positive.
-/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset

namespace PairSignal

def position (t : ℝ) (p : MacroPoint) : ℝ := p.1-t*p.2.1

def score (t c : ℝ) (p : MacroPoint) : ℝ :=
  p.2.1*(p.2.2.2-t*p.2.2.1-c*p.2.1)

def mass (t : ℝ) (p : MacroPoint) : ℝ := hat (position t p)*p.2.1^2

def mixed (t : ℝ) (p : MacroPoint) : ℝ :=
  hat (position t p)*(p.2.1*(p.2.2.2-t*p.2.2.1))

theorem mass_cont : Continuous (Function.uncurry mass) := by
  unfold Function.uncurry mass position
  exact (hat_cont.comp (by fun_prop)).mul (by fun_prop)

theorem mixed_cont : Continuous (Function.uncurry mixed) := by
  unfold Function.uncurry mixed position
  exact (hat_cont.comp (by fun_prop)).mul (by fun_prop)

theorem mass_nonneg (t : ℝ) (p : MacroPoint) : 0 ≤ mass t p :=
  mul_nonneg (hat_nonneg _) (sq_nonneg _)

theorem mixed_error (t c : ℝ) (p : MacroPoint) :
    mixed t p-c*mass t p = hat (position t p)*score t c p := by
  unfold mixed mass score
  ring

end PairSignal

open PairSignal

variable {I J : Type*} {K : Set MacroPoint}

namespace PairCloud

variable (D : PairCloud I J)

def weightedError (n : ℕ) (t c : ℝ) : ℝ :=
  ∑ i ∈ D.window n, hat (position t (D.pt n i))*score t c (D.pt n i)

theorem weighted_eq (n : ℕ) (t c : ℝ) :
    D.weightedError n t c / D.radius n = D.reading mixed n t - c*D.reading mass n t := by
  unfold weightedError reading empirical
  rw [← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  simp only [mixed_error]

/-- Uniformly on bounded clock marks the finite error controls distance
to one continuous profile, up to an arbitrarily small additive tolerance. -/
def Profile (F : ℝ → ℝ) (κ : ℝ) : Prop :=
  Continuous F ∧ 0 < κ ∧ ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t c : ℝ, |t| ≤ 2 → |c| ≤ B →
      κ*D.radius n*|c-F t| ≤ |D.weightedError n t c| + ε*D.radius n

private theorem compare_profile {t c B ε κ d m : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hd : κ ≤ d) (hB : 0 < B) (hc : |c| ≤ B)
    (h₁ : |m-D.reading mixed n t| ≤ ε/(1+B))
    (h₂ : |d-D.reading mass n t| ≤ ε/(1+B)) :
    κ*D.radius n*|c-m/d| ≤ |D.weightedError n t c| + ε*D.radius n := by
  have hpos := hκ.trans_le hd
  have h₀ := D.pos n
  have hu : κ*|c-m/d| ≤ |m-c*d| := by
    calc
      _ ≤ d * |c-m/d| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ = |(c-m/d)*d| := by rw [abs_mul,abs_of_pos hpos,mul_comm]
      _ = |m-c*d| := by rw [sub_mul,div_mul_cancel₀ _ hpos.ne',abs_sub_comm]
  have hv : |c*(d-D.reading mass n t)| ≤ B*(ε/(1+B)) := by
    rw [abs_mul]
    exact mul_le_mul hc h₂ (abs_nonneg _) hB.le
  have htri := abs_sub_le (m-c*d) (D.reading mixed n t-c*D.reading mass n t) 0
  rw [sub_zero,sub_zero,← D.weighted_eq,abs_div,abs_of_pos h₀] at htri
  have haux := abs_sub (m-D.reading mixed n t) (c*(d-D.reading mass n t))
  rw [show m-D.reading mixed n t-c*(d-D.reading mass n t) =
    m-c*d-(D.reading mixed n t-c*D.reading mass n t) by ring] at haux
  rw [← D.weighted_eq] at haux
  have he : ε/(1+B)+B*(ε/(1+B)) = ε := by
    rw [← one_add_mul,mul_div_cancel₀ _ (by positivity : 1+B ≠ 0)]
  have hb : κ*|c-m/d|-ε ≤ |D.weightedError n t c|/D.radius n := by
    linarith only [hu,hv,htri,haux,h₁,he]
  have hf := (le_div_iff₀ h₀).mp hb
  linarith only [hf]

theorem profile_exists (hm : D.MomentData) (hi : D.InsideMass K)
    (hs : ∃ v : ℝ, |v| ≤ 1 ∧ v ≠ 0 ∧ ∀ x : ℝ, |x| < 5 → ∃ a b, (x,v,a,b) ∈ K) :
    ∃ F κ, D.Profile F κ := by
  obtain ⟨v,hv,hne,hfull⟩ := hs
  obtain ⟨d,hcd,hud,hd⟩ := D.reading_limit hm mass_cont
  obtain ⟨m,hcm,hum,_⟩ := D.reading_limit hm mixed_cont
  let A := Set.Icc (-2:ℝ) 2
  have ha : IsCompact A := isCompact_Icc
  have hpos : ∀ t ∈ A, 0 < d t := by
    intro t ht
    have h₀ : |t| ≤ 2 := abs_le.mpr ht
    have htv : |t*v| < 5 := by
      rw [abs_mul]
      have hh := mul_le_mul h₀ hv (abs_nonneg _) (by norm_num)
      linarith
    obtain ⟨a,b,hp⟩ := hfull _ htv
    have hh : 0 < mass t (t*v,v,a,b) := by
      simp only [mass,position,sub_self,hat_zero,one_mul]
      exact sq_pos_of_ne_zero hne
    exact D.empirical_positive hi hp (mass_cont.comp (continuous_const.prodMk continuous_id))
      hh (mass_nonneg t) (hd t)
  obtain ⟨t₀,h₀,hmin⟩ := ha.exists_isMinOn (show A.Nonempty from
    ⟨0,by norm_num [A]⟩) hcd.continuousOn
  let κ := d t₀
  have hκ : 0 < κ := hpos t₀ h₀
  let F := fun t => m t / max κ (d t)
  refine ⟨F,κ,hcm.div (continuous_const.max hcd)
    (fun _ => (hκ.trans_le (le_max_left _ _)).ne'),hκ,?_⟩
  intro B hB ε hε
  have htol : 0 < ε/(1+B) := by positivity
  have hd' := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hud A ha) _ htol
  have hm' := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hum A ha) _ htol
  filter_upwards [hd',hm'] with n hn₁ hn₂
  intro t c ht hc
  have hmem : t ∈ A := abs_le.mp ht
  have hh : κ ≤ d t := hmin hmem
  have h₁ := hn₂ t hmem
  have h₂ := hn₁ t hmem
  rw [Real.dist_eq] at h₁ h₂
  unfold F
  rw [max_eq_right hh]
  exact D.compare_profile hκ hh hB hc h₁.le h₂.le

end PairCloud

end Lift30
