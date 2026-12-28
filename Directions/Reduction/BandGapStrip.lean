module

public import Directions.Reduction.BandGapGap
public import Directions.Reduction.BandGapMetric
public import Directions.Reduction.BandGapCharge
public import Directions.Reduction.OccupancyAcross

/-!
# A direction-count bound for a strip of arbitrary orientation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


theorem axis (hz : z ≠ 0) : ∃ v : ℂ, ‖v‖ = 1 ∧ det v z = ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  refine ⟨‖z‖⁻¹ • (-(I*z)),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
      norm_neg,norm_mul,norm_I,one_mul,inv_mul_cancel₀ hp.ne']
  · have he : ‖z‖⁻¹ * (normSq z) = ‖z‖ := by
      rw [← Complex.sq_norm,sq,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    simp only [det,smul_re,smul_im,smul_eq_mul,neg_re,neg_im,I_mul_re,I_mul_im]
    rw [normSq_apply] at he
    linarith

/-- A set in a narrow strip cannot exceed the enlarged direction count by
more than one plus the sacrificed fraction, unless its diameter is small. -/
theorem strip (hg : General P) (hS : S ⊆ P)
    (hx : x ∈ S) (hy : y ∈ S) (hu : ‖u‖ = 1)
    (ha : 0 < a) (hgap : 0 < g) (hs : 0 ≤ s) (hwidth : 2*w ≤ s*g)
    (hspan : (a:ℝ)*g < ‖y-x‖)
    (hslim : ∀ p ∈ S, ∀ q ∈ S, |det u p - det u q| ≤ w) :
    (1 - (a:ℝ)⁻¹) * S.card ≤ ((node (codes P) s (code u)).card : ℝ) + 1 := by
  have hne : y-x ≠ 0 := norm_pos_iff.mp <| lt_trans (by positivity) hspan
  obtain ⟨v,hv,hd⟩ := axis hne
  rw [← hd,det_diff] at hspan
  obtain ⟨l,h₁,h₂⟩ := exists_between (show det v x < det v y - (a:ℝ)*g by linarith)
  obtain ⟨X,hX,Y,hY,hxn,hyn,hc,hsep⟩ :=
    gap ha hgap S (det v) ⟨x,hx,h₁⟩ ⟨y,hy,by linarith⟩
  have hxy := Occupancy.bridge_lower hg (Subset.trans hX hS) (Subset.trans hY hS) hxn hyn
    (u := v) (fun p hp q hq => by linarith [hsep p hp q hq])
  have hsub : Third.crossCodes X Y ⊆ node (codes P) s (code u) := by
    intro d h
    obtain ⟨p,hp,q,hq,hpq,rfl⟩ := Third.mem_cross.mp h
    exact mem_node.mpr ⟨code_sub_mem (hS (hX hp)) (hS (hY hq)) hpq,
      narrow hu hv hgap hs hwidth (hslim q (hY hq) p (hX hp)) (hsep p hp q hq)⟩
  have hl := hxy.trans (Nat.add_le_add_right (card_le_card hsub) 1)
  exact hc.trans (by exact_mod_cast hl)

end BandGap

end Directions
