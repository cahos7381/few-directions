/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedProduct
public import Mixed31.MixedNormalized
public import Toric31.ToricMultiplierCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

theorem mono_at_unit {r : ℕ} (v : Fin r → ℂ) (i : Fin r) :
    mono v (unit i)=v i := by
  unfold mono unit
  rw [prod_eq_single i]
  · simp
  · intro j _ h; simp [h]
  simp

theorem multiplier_power_bound (h₁ : 1∈L) (hn : L.card=d+1)
    (hL : ∀ x∈L,x≠0) (k : ℕ) :
    ((insert 1 L)^k).card ≤ (k+d).choose d := by
  obtain ⟨p,hp,he⟩ := Toric.Volume.enumerate h₁ hn hL
  have h (y : ℂ) (hy : y∈L) : ∃ a∈standard d, mono p a=y := by
    rcases he _ hy with rfl|⟨i,rfl⟩
    · exact ⟨_,Toric.Spike.zero,Toric.Basis.mono_zero p⟩
    exact ⟨_,step i,mono_at_unit p i⟩
  rw [insert_eq_of_mem h₁,←Toric.Spike.count]
  suffices L^k ⊆ (k • standard d).image (mono p) from
    (card_le_card this).trans card_image_le
  induction k with
  | zero =>
    intro z hz
    rw [pow_zero,Finset.mem_one] at hz
    rw [hz,zero_smul]
    exact mem_image.mpr ⟨0,Finset.mem_zero.mpr rfl,Toric.Basis.mono_zero p⟩
  | succ k ih =>
    rw [pow_succ,succ_nsmul]
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (ih hx)
    obtain ⟨b,hb,rfl⟩ := h y hy
    exact mem_image.mpr ⟨a+b,add_mem_add ha hb,
      by simp only [mono,Pi.add_apply,zpow_add₀ (hp _),prod_mul_distrib]⟩

namespace Coordinates

theorem power_injective (h : Coordinates L u q f B) :
    Function.Injective (fun a => (mono (Fin.cons u q) a)^f) := by
  intro a b he
  dsimp only at he
  rw [←h.mono_multiple,←h.mono_multiple] at he
  have hf := h.pos
  funext i
  have hi := congrFun (h.product_injective he) i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by positivity : (f:ℤ)≠0) hi

theorem minimal_torsion (h : Coordinates L u q f B) (h₁ : 1∈L) (hn : L.card=d+2) : f=1 := by
  obtain ⟨N,hN,_,hl⟩ := h.normalized_growth
  have he := le_of_tendsto_of_tendsto' hl (choose_norm (d+1)) (fun n =>
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (multiplier_power_bound h₁ hn h.nonzero n)) (by positivity))
  have hq : (f:ℝ)*N ≤ 1 := by
    rw [←mul_div_assoc] at he
    exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<(d+1).factorial)).mp he
  have hf : f*N≤1 := by exact_mod_cast hq
  exact le_antisymm ((Nat.le_mul_of_pos_right _ hN).trans hf) h.pos

theorem exponents_card (h : Coordinates L u q f B) :
    (L.image (fun x => x^f)).card=B.card := by
  let v : Grid (d+1) → ℂ := fun a => (mono (Fin.cons u q) a)^f
  have hin : Function.Injective v := h.power_injective
  have hh : L.image (fun x => x^f)=B.image v := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨a,ha,τ,hτ,rfl⟩ := h.cover _ hx
      exact mem_image.mpr ⟨a,ha,by rw [mul_pow,hτ,one_mul]⟩
    intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,τ,hτ,he⟩ := h.realized _ ha
    exact mem_image.mpr ⟨x,hx,by rw [he,mul_pow,hτ,one_mul]⟩
  rw [hh,card_image_of_injective _ hin]

theorem support_bounds (h : Coordinates L u q f B) :
    B.card ≤ L.card ∧ L.card ≤ f*B.card := by
  refine ⟨(exponents_card h).symm.le.trans card_image_le,?_⟩
  rw [←h.phase_product_card h.pos,←h.base]
  apply card_le_card
  intro z hz
  exact Finset.mem_mul.mpr ⟨1,one_phase h.pos,z,mem_insert_of_mem hz,one_mul z⟩

theorem phase_necessary (h : Coordinates L u q f B) (h₁ : 1∈L)
    (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
      atTop (𝓝 ((N:ℝ)/(d+1).factorial))) :
    Toric.Volume.PhaseData (d+1) f N B.card L.card :=
  ⟨h.pos,Toric.Volume.possible h.origin h.generate ht,h.support_bounds.1,h.support_bounds.2,
    h.minimal_torsion h₁⟩

end Coordinates

end Mixed

end ComplexGap


end Directions.Critical
