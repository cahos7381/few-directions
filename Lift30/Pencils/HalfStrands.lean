/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfKernel

/-!
# Lifting the six residues to their prime-to-six components
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m d : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

def Reads (d : ℕ) (F : Form) (y : ℂ) : Prop :=
  ∃ x∈roots d, F.Holds x y

structure Strands (d : ℕ) (F : Form) : Prop where
  pos : 0<d
  coprime : Nat.Coprime 6 d
  proper : F.Proper
  sees : ∀ w∈roots 6, ∃ u∈roots d, Reads d F (w*u)

theorem split_six (hd : 0<d) (hc : Nat.Coprime 6 d) {y : ℂ} (hy : y^6∈roots d) :
    ∃ w u : ℂ, w∈roots 6 ∧ u∈roots d ∧ y=w*u := by
  have hp : (roots d).image (fun u => u^6)=roots d := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro x hx
      rw [mem_roots hd,←pow_mul,mul_comm,pow_mul,(mem_roots hd).mp hx,one_pow]
    rw [card_image_of_injOn (show Set.InjOn (fun u : ℂ => u^6) ↑(roots d)
      from fun _ h _ h' => Polar.injective_power hd hc h h')]
  obtain ⟨u,hu,he⟩ := mem_image.mp (show y^6∈(roots d).image (fun u => u^6) by rwa [hp])
  have hn := unit_ne (roots_unit hd hu)
  exact ⟨y/u,u,(mem_roots (by decide)).mpr (by rw [div_pow,he.symm,div_self (pow_ne_zero _ hn)]),
    hu,(div_mul_cancel₀ _ hn).symm⟩

theorem Frame.strands (h : Frame v T X Y m)
    (hp : (halfClass T Y m 1).card=3) (hn : (halfClass T Y m (-1)).card=3) :
    ∃ d F, Strands d F := by
  obtain ⟨d,hd,hc,hk⟩ := h.kernel hp hn
  obtain ⟨i,hi,he⟩ := h.sixth hp hn
  have hx₀ := unit_ne (roots_unit h.pos (h.hx i hi))
  have hy₀ := unit_ne (roots_unit h.pos (h.hy i hi))
  have hx (j) (hj : j∈T) : X j/X i∈roots d := by
    apply (hk _).mpr
    exact ⟨by rw [mem_roots h.pos,div_pow,(mem_roots h.pos).mp (h.hx _ hj),
      (mem_roots h.pos).mp (h.hx _ hi),div_one],vratio (h.ux hi) (h.close _ hj _ hi)⟩
  have hy (j) (hj : j∈T) : (Y j/Y i)^6∈roots d := by
    have hu : v (Y j/Y i)=1 := by rw [map_div₀,h.uy hj,h.uy hi,div_one]
    apply (hk _).mpr
    constructor
    · rw [mem_roots h.pos,←pow_mul,mul_comm,pow_mul,div_pow,(mem_roots h.pos).mp (h.hy _ hj),
        (mem_roots h.pos).mp (h.hy _ hi),div_one,one_pow]
    rw [←red_eq (by rw [map_pow,hu,one_pow]) (map_one v).le,red_one,red_pow hu,
      red_div (h.uy hj) (h.uy hi),div_pow,he _ hj,div_self (pow_ne_zero _ (red_unit (h.uy hi)))]
  choose! w u hw hu hs using fun j hj => split_six hd hc (hy j hj)
  have hv (j) (hj : j∈T) : red v (Y j)=red v (Y i)*red v (w j) := by
    have hv' := valroot v hd (hu j hj)
    have ht := ((hk _).mp (hu j hj)).2
    have h₁ : red v (u j)=1 := (red_eq hv'.le (map_one v).le).mpr ht |>.trans (red_one v)
    have h₂ := congrArg (red v) (hs _ hj)
    rw [red_div (h.uy hj) (h.uy hi),red_mul (valroot v (by decide) (hw _ hj)).le hv'.le,
      h₁,mul_one,div_eq_iff (red_unit (h.uy hi)),mul_comm] at h₂
    exact h₂
  have inj : Set.InjOn w ↑T := by
    intro j hj k hk he
    apply h.hj hj hk
    change red v (Y j)=red v (Y k)
    rw [hv _ hj,hv _ hk,he]
  have all : T.image w=roots 6 := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr hw)
    rw [card_image_of_injOn inj,card_roots (by decide),←cut h.odd.pos h.hy,hp,hn]
  obtain ⟨F,hf,hg⟩ := h.graph
  refine ⟨d,F.scale (X i) (Y i),hd,hc,scale_proper hf hx₀ hy₀,fun z hz => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show z∈T.image w by rwa [all])
  refine ⟨u j,hu _ hj,X j/X i,hx _ hj,?_⟩
  rw [Form.scale_iff,←hs _ hj,mul_div_cancel₀ _ hx₀,mul_div_cancel₀ _ hy₀]
  exact hg _ hj

end Residue
end HalfFan

end Directions.BandGap.Lift

