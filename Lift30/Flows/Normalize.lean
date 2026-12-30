module

public import Lift30.Flows.QuadraticFit

/-! # Large windows of normalized tangent errors

A vanishing heavy perturbation vanishes everywhere. If the labelled
solution is not quadratic, every sufficiently large scale admits a
uniformly bounded normalization defeating every rescaled quadratic by
at least one quarter of the unit error.
-/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*} {v u A B : I → ℝ} {τ d : J → ℝ}
    {E : I → I → J → Prop} {W : Set J} {w : Fin 6 → ℝ}
    {h g η ρ M R e H : ℝ} {P : ℝ → ℝ}

def fitResidual (τ d : J → ℝ) (P : ℝ → ℝ) (e : ℝ) (k : J) : ℝ :=
  (d k - P (τ k))/e

def WindowWitness (τ d : J → ℝ) (W : Set J) (R : ℝ) : Prop :=
  ∀ Q, ClockQuadratic Q → ∃ k ∈ W, |τ k| ≤ R ∧ 1/4 ≤ |d k-Q (τ k/R)|

theorem QuadraticFit.unit (hf : QuadraticFit τ d (labelWindow τ W R) P e) :
    HeavyBound τ (fitResidual τ d P e) W R 1 := by
  intro k hk hτ
  unfold fitResidual
  rw [abs_div,abs_of_pos hf.positive]
  exact (div_le_one hf.positive).mpr (hf.error k ⟨hk,hτ⟩)

theorem QuadraticFit.defeats (hf : QuadraticFit τ d (labelWindow τ W R) P e) :
    WindowWitness τ (fitResidual τ d P e) W R := by
  intro Q hQ
  obtain ⟨k,⟨hk,hτ⟩,hw⟩ := hf.witness _ (hf.polynomial.adjust hQ e R)
  refine ⟨k,hk,hτ,?_⟩
  unfold fitResidual
  rw [div_sub' hf.positive.ne',sub_sub,abs_div,abs_of_pos hf.positive]
  apply (le_div_iff₀ hf.positive).mpr
  linarith only [hw]

theorem Tangent.fit (hd : Tangent v τ E A B d)
    (hs : ∀ i j k, E i j k → u i-u j = τ k*(v i-v j))
    (hp : ClockQuadratic P) (e : ℝ) :
    ∃ U V, Tangent v τ E U V (fitResidual τ d P e) := by
  obtain ⟨a,b,c,hp⟩ := hp
  refine ⟨fun i => (A i + b*v i + c*u i)/e,fun i => (B i-a*v i)/e,?_⟩
  intro i j k he
  have h₀ := hd.residual hs a b c i j k he
  simp only [fitResidual,hp,← sub_div,← mul_div_assoc]
  exact congrArg (fun x => x/e) h₀

namespace TangentSupply

variable (D : TangentSupply v u τ E W w h g η ρ M)
include D

/-- The count hypotheses themselves supply a triple of distinct heavy times. -/
theorem threeTimes (p : I) : ThreeTimes τ W := by
  obtain ⟨S,hedge,hgen,hp,_⟩ := D.boxes.cover p p
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk,_⟩ := hp
  obtain ⟨r,hr,er⟩ := hedge i hi j hj hij
  obtain ⟨s,hs,es⟩ := hedge i hi k hk hik
  obtain ⟨t,ht,et⟩ := hedge j hj k hk hjk
  apply ThreeTimes.of_ne hr hs ht
  · rw [er,es]
    exact hgen i hi j hj k hk hij hik hjk
  · rw [er,et,secTime_symm v u i j]
    exact hgen j hj i hi k hk hij.symm hjk hik
  · rw [es,et,secTime_symm v u i k,secTime_symm v u j k]
    exact hgen k hk i hi j hj hik.symm hjk.symm hij

/-- No active label can carry a perturbation invisible to the heavy labels. -/
theorem zero_all (hd : Tangent v τ E A B d)
    (hactive : ∀ k, ∃ i j, i ≠ j ∧ E i j k)
    (hzero : ∀ k ∈ W, d k = 0) : ∀ k, d k = 0 := by
  intro k
  obtain ⟨p,q,hne,he⟩ := hactive k
  let T := max (M+1) (max (|u p|/(g/16)) (|u q|/(g/16)))
  have hM : M < T := lt_of_lt_of_le (by linarith : M < M+1) (le_max_left _ _)
  have hT := D.threshold.trans_lt hM
  have ht : M < |T| := by rwa [abs_of_pos hT]
  have hp : TargetLevel v (display u (-h*T) T) h g p := .inr
    (BoxSupply.centered_height D.centers.scale.pos hT
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hq : TargetLevel v (display u (-h*T) T) h g q := .inr
    (BoxSupply.centered_height D.centers.scale.pos hT
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hb : HeavyBound τ d W (shrinkFactor g*|T|) 0 := by
    intro j hj _
    rw [hzero j hj,abs_zero]
  obtain ⟨a,b,hm⟩ := D.three_marks hd ht le_rfl hb (D.centered T hM) hp hq hp
  have h₀ := hm p (.inl rfl)
  have h₁ := hm q (.inr (.inl rfl))
  simp only [MarkBound,mul_zero,abs_nonpos_iff] at h₀ h₁
  have hscale := hd.edge hT.ne' he (D.at_edge hne he) (-h*T)
  rw [← markEdge_gauge D.speeds _ _ _ a b,markEdge,h₀.1,h₀.2,h₁.1,h₁.2,
    sub_zero,mul_zero,sub_zero] at hscale
  exact (mul_eq_zero.mp hscale.symm).resolve_left (sub_ne_zero.mpr (D.speeds.ne hne))

theorem nonquadratic_heavy (hd : Tangent v τ E A B d)
    (hactive : ∀ k, ∃ i j, i ≠ j ∧ E i j k)
    (hn : Nonquadratic τ d Set.univ) : Nonquadratic τ d W := by
  rintro ⟨P,⟨a,b,c,hp⟩,he⟩
  have hres := hd.residual D.secant a b c
  have h₀ := D.zero_all hres hactive (fun k hk => sub_eq_zero.mpr ((he k hk).trans (hp _)))
  exact hn ⟨P,⟨a,b,c,hp⟩,fun k _ => (sub_eq_zero.mp (h₀ k)).trans (hp _).symm⟩

/-- Simultaneously bounded on the enlarged window, normalized on the small
one, and admitting a witness against each individual candidate polynomial. -/
theorem normalize (p : I) (hd : Tangent v τ E A B d)
    (hactive : ∀ k, ∃ i j, i ≠ j ∧ E i j k)
    (hn : Nonquadratic τ d Set.univ) (C : ℝ) :
    ∃ L R₀ : ℝ, 1 ≤ L ∧ M ≤ R₀ ∧ ∀ R ≥ R₀, ∃ P e U V,
      QuadraticFit τ d (labelWindow τ W R) P e ∧
      Tangent v τ E U V (fitResidual τ d P e) ∧
      HeavyBound τ (fitResidual τ d P e) W R 1 ∧
      HeavyBound τ (fitResidual τ d P e) W (C*R) L ∧
      WindowWitness τ (fitResidual τ d P e) W R := by
  obtain ⟨L,hL,henlarge⟩ := D.uniform_enlargement C
  obtain ⟨r,hr⟩ := (D.nonquadratic_heavy hd hactive hn).eventual (D.threeTimes p)
  refine ⟨L,max M r,hL,le_max_left _ _,?_⟩
  intro R hR
  obtain ⟨hM,hr'⟩ := max_le_iff.mp hR
  obtain ⟨ht,hn'⟩ := hr R hr'
  obtain ⟨P,e,hfit⟩ := quadratic_fit_exists (D.finite R) ht hn'
  obtain ⟨U,V,hUV⟩ := hd.fit D.secant hfit.polynomial e
  refine ⟨P,e,U,V,hfit,hUV,hfit.unit,?_,hfit.defeats⟩
  simpa using henlarge U V _ hUV R 1 hM zero_le_one hfit.unit

end TangentSupply

end Lift30
