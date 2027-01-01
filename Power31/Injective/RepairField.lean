/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.Repair

/-!
# Algebraicity of every projective ratio in a repaired family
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


namespace Repair
open IntermediateField
variable {M : ℝ} {K : IntermediateField ℚ ℝ}

theorem secant (hf : Repair v u t E W M)
    (hv : Function.Injective v) (he : ∀ i j k, E i j k → u i-u j=t k*(v i-v j))
    (h : E i j k) : secTime v u i j = t k :=
  (div_eq_iff (sub_ne_zero.mpr (hv.ne (hf.apart h)))).mpr (he _ _ _ h)

theorem frame (hf : Repair v u t E W M)
    (hv : Function.Injective v) (he : ∀ i j k, E i j k → u i-u j=t k*(v i-v j))
    {R : Set J} (h : MarkedFrame v u t E R P) (hd : ∀ k ∈ R, t k ∈ K) :
    ∃ a b, a ≠ b ∧ ∀ i ∈ P, Chart K v u a b i := by
  obtain ⟨H,⟨a,ha,b,hb,hab⟩,hh,ht,hP⟩ := h
  have h₀ : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → secTime v u i j ∈ K := by
    intro i hi j hj hij
    obtain ⟨k,hk,h₁⟩ := hh i hi j hj hij
    rw [hf.secant hv he h₁]
    exact hd k hk
  have h₁ := Chart.left K v u a b
  have h₂ := Chart.right hv hab (h₀ b hb a ha hab.symm)
  have hall : ∀ i ∈ H, Chart K v u a b i := by
    intro i hi
    by_cases hia : i = a
    · exact hia.symm ▸ h₁
    by_cases hib : i = b
    · exact hib.symm ▸ h₂
    exact Chart.meet hv h₁ h₂ (h₀ i hi a ha hia)
      (h₀ i hi b hb hib) (ht i hi a ha b hb hia hib hab)
  refine ⟨a,b,hab,?_⟩
  intro r hr
  obtain ⟨i,hi,j,hj,k,hk,m,hm,hik,hjm,hn⟩ := hP r hr
  apply Chart.meet hv (hall i hi) (hall j hj)
  · rw [hf.secant hv he hik]
    exact hd k hk
  · rw [hf.secant hv he hjm]
    exact hd m hm
  rwa [hf.secant hv he hik,hf.secant hv he hjm]

theorem charts (hf : Repair v u t E W M)
    (hv : Function.Injective v) (he : ∀ i j k, E i j k → u i-u j=t k*(v i-v j))
    (hd : ∀ k ∈ Seeds t W M, t k ∈ K) (p q : I) :
    ∀ i, Chart K v u p q i := by
  have hs : ∀ k ∈ Repaired v u t E W, t k ∈ K := by
    apply hf.generate hd
    intro R k i j hij h₁ h₂ h₃
    obtain ⟨a,b,hab,hc⟩ := hf.frame hv he h₂ h₃
    rw [←hf.secant hv he h₁]
    exact Chart.secant hv hab (hc i (by simp)) (hc j (by simp))
  intro i
  obtain ⟨a,b,hab,hc⟩ := hf.frame hv he (hf.cover p q i) hs
  exact Chart.rebase hv hab (hc p (by simp)) (hc q (by simp)) (hc i (by simp))

theorem algebraic (hf : Repair v u t E W M)
    (hv : Function.Injective v) (he : ∀ i j k, E i j k → u i-u j=t k*(v i-v j))
    (hpq : p ≠ q) (hr : ClockRigidity v t E) (a b c d : J) :
    IsAlgebraic ℚ (crossRatio (t a) (t b) (t c) (t d)) := by
  let S := t '' Seeds t W M
  let L := adjoin ℚ S
  let : Algebra.EssFiniteType ℚ L :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite ((hf.finite M).image t))
  have hc := hf.charts hv he (K:=L) (fun k hk =>
    subset_adjoin ℚ S (Set.mem_image_of_mem _ hk)) p q
  have ht : ∀ k, t k ∈ L := by
    intro k
    obtain ⟨i,j,_,hij⟩ := hf.active k
    rw [←hf.secant hv he hij]
    exact Chart.secant hv hpq (hc i) (hc j)
  let V : I → L := fun i => ⟨normV v p q i,(hc i).1⟩
  let U : I → L := fun i => ⟨normU v u p q i,(hc i).2⟩
  let T : J → L := fun k => ⟨t k,ht k⟩
  have hs : ∀ i j k, E i j k → U i-U j = T k*(V i-V j) := by
    intro i j k h
    apply Subtype.ext
    change normU v u p q i - normU v u p q j =
      t k * (normV v p q i - normV v p q j)
    unfold normU normV
    rw [←sub_div,←sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      he i j k h,mul_div_assoc]
  obtain ⟨_,hcross⟩ := Lift30.clock_numberField V U T E L.val.toRingHom hs
    (hr.normalize hv hpq)
  exact IsAlgebraic.algHom L.val (mem_algebraicClosure_iff.mp (hcross a b c d))

end Repair
end Directions.BandGap.Lift.Exact
