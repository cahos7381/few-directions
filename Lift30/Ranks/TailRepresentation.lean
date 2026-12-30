/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailDensity
public import Lift30.Fields.LatticeLimits
public import Directions.Occupancy.Coordinates

/-!
# Transferring the arithmetic windows to the moving real frame
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
  {g : Grid ℤ} {Q : ℤ → K × K} {v u τ : ℤ → ℝ}

structure Represents (σ : K →ₐ[ℚ] ℝ) (Q : ℤ → K × K) (v u : ℤ → ℝ) (C : Chart) (t : ℂ) : Prop where
  fst : ∀ i, v i = t.re + C.a*σ (Q i).1 + C.b*σ (Q i).2
  snd : ∀ i, u i = t.im + C.c*σ (Q i).1 + C.d*σ (Q i).2

variable {C : Chart} {t : ℂ}

theorem Represents.onSet (h : Represents σ Q v u C t) (r : ℕ) :
    C.onSet σ Q (point v u) (ranks r) :=
  ⟨t,fun i _ => ⟨h.fst i,h.snd i⟩⟩

theorem Represents.turn (h : Represents σ Q v u C t) (i j k : ℤ) :
    Directions.turn (point v u i) (point v u j) (point v u k) =
      (C.a*C.d-C.b*C.c)*σ (det (Q i) (Q j) (Q k)) := by
  simp only [Directions.turn, Directions.det, point, Complex.sub_re, Complex.sub_im,
    h.fst,h.snd,det,map_sub,map_mul]
  ring

theorem Represents.free (h : Represents σ Q v u C t) (hr : RankInput g v u τ) :
    Free Q := by
  obtain ⟨B,hB⟩ := hr.bounded
  refine ⟨B+1,fun S hS => ?_⟩
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let R := S.sup Int.natAbs
  have hs : S ⊆ ranks R := by
    intro k hk
    have hle : k.natAbs ≤ R := le_sup (f:=Int.natAbs) hk
    rw [ranks,mem_Icc]
    omega
  have hp := point_injective (u:=u) hr.injective
  by_contra! hn
  have hlin : (S.image (point v u)).card ≤ B := by
    apply (hB R).by_code (image_subset_image hs) (p:=point v u i)
      (d:=code (point v u j-point v u i))
    intro x hx hxi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    apply (code_eq_iff_det (sub_ne_zero.mpr hxi) (sub_ne_zero.mpr (hp.ne hij.symm))).mpr
    change Directions.turn (point v u i) (point v u k) (point v u j) = 0
    rw [h.turn,hn i hi k hk j hj,map_zero,mul_zero]
  rw [card_image_of_injective _ hp] at hlin
  omega

theorem Represents.span (h : Represents σ Q v u C t) (a b : K) (i j k l : ℤ) :
    spans a b (Q i) (Q j) (Q k) (Q l) ↔
      spans (σ a) (σ b) (v i,u i) (v j,u j) (v k,u k) (v l,u l) := by
  let dx := σ (Q l).1 - σ (affine a b (Q i).1 (Q j).1 (Q k).1)
  let dy := σ (Q l).2 - σ (affine a b (Q i).2 (Q j).2 (Q k).2)
  have hx : v l - affine (σ a) (σ b) (v i) (v j) (v k) = C.a*dx + C.b*dy := by
    simp only [dx,dy,affine,h.fst,map_add,map_mul,map_sub]
    ring
  have hy : u l - affine (σ a) (σ b) (u i) (u j) (u k) = C.c*dx + C.d*dy := by
    simp only [dx,dy,affine,h.snd,map_add,map_mul,map_sub]
    ring
  constructor
  · rintro ⟨h₁,h₂⟩
    have hx' : dx = 0 := sub_eq_zero.mpr (congrArg σ h₁)
    have hy' : dy = 0 := sub_eq_zero.mpr (congrArg σ h₂)
    exact ⟨sub_eq_zero.mp (by rw [hx,hx',hy'];ring),
      sub_eq_zero.mp (by rw [hy,hx',hy'];ring)⟩
  rintro ⟨h₁,h₂⟩
  have h₁' := hx.symm.trans (sub_eq_zero.mpr h₁)
  have h₂' := hy.symm.trans (sub_eq_zero.mpr h₂)
  constructor
  · apply σ.injective
    apply sub_eq_zero.mp
    change dx = 0
    apply mul_left_cancel₀ C.inv
    linear_combination C.d*h₁' - C.b*h₂'
  apply σ.injective
  apply sub_eq_zero.mp
  change dy = 0
  apply mul_left_cancel₀ C.inv
  linear_combination C.a*h₂' - C.c*h₁'

end Directions.BandGap.Lift.Tail
