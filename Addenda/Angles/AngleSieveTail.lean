module

public import Addenda.Angles.AngleSieveRigid

/-!
# Primitive orders of a mobile cell eventually exhaust the whole divisibility class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

variable [Fintype ι]

theorem spectrum_dvd (h : N∈spectrum a f) : period a f∣N := by
  obtain ⟨z,hz,_⟩ := h
  exact period_dvd ⟨z,hz⟩

theorem fill (hf : normalized a f) (hh : mobile a f)
    (hN : room (Fintype.card ι) N) :
    N∈spectrum a f ↔ period a f∣N := by
  refine ⟨spectrum_dvd,fun hd => ?_⟩
  obtain ⟨M,⟨z,hz⟩,hb⟩ := initial a f
  obtain ⟨w,φ,hφ,ht,hl⟩ := motion hf hh
  obtain ⟨K,hk,he⟩ := enough_room hb hN
  have hm := period_dvd (show M∈support a f from ⟨z,hz⟩)
  have hv : period a f∣K :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hm _)).mpr (he ▸ hd)
  obtain ⟨v,hv⟩ := (support_large hf hk).mpr hv
  exact primitive_grid hz hv ht hl hφ he

theorem large (hf : normalized a f) (hh : mobile a f)
    (hN : primitiveBound (Fintype.card ι)≤N) :
    N∈spectrum a f ↔ period a f∣N :=
  fill hf hh (bound_room (Fintype.card_pos_iff.mpr ⟨a⟩) hN)

theorem spectrum_period (hf : normalized a f) (hh : mobile a f) :
    (∃ H : ℕ,∀ N≥H,N∈spectrum a f ↔ N+h∈spectrum a f) ↔ period a f∣h := by
  constructor
  · rintro ⟨H,hs⟩
    let t := max H (primitiveBound (Fintype.card ι))
    let M := t*period a f
    have ht : t≤M := Nat.le_mul_of_pos_right _ (period_pos a f)
    have hn : M∈spectrum a f := (large hf hh ((le_max_right ..).trans ht)).mpr (dvd_mul_left ..)
    exact (Nat.dvd_add_iff_right (spectrum_dvd hn)).mpr
      (spectrum_dvd ((hs M ((le_max_left ..).trans ht)).mp hn))
  intro hd
  refine ⟨primitiveBound (Fintype.card ι),fun M hm => ?_⟩
  rw [large hf hh hm,large hf hh (hm.trans (Nat.le_add_right M h)),Nat.dvd_add_iff_left hd]

theorem mobile_of_large (hf : normalized a f) (hn : N∈spectrum a f)
    (hl : tinyCost (Fintype.card ι)<N) : mobile a f := by
  by_contra he
  rw [(rigid_iff hf he).mp hn] at hl
  exact hl.not_ge (period_le hf)

end AngleSieve

end Directions
