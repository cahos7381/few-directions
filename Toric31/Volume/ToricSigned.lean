/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricPhaseSupport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Shape Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

theorem generated_real (hr : ∀ y∈L,y.im=0) (hx : x∈generated L) : x.im=0 := by
  rw [←Complex.conj_eq_iff_im]
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx|hx
    · exact Complex.conj_eq_iff_im.mpr (hr _ hx)
    have h := Complex.conj_eq_iff_im.mpr (hr _ (Set.mem_inv.mp hx))
    rwa [map_inv₀,inv_inj] at h
  | one => exact map_one _
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

theorem generated_positive (hr : ∀ y∈L,y.im=0) (hp : ∀ y∈L,0<y.re)
    (hx : x∈generated L) : 0<x.re := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx|hx
    · exact hp _ hx
    have h := hp _ (Set.mem_inv.mp hx)
    rw [Complex.inv_re] at h
    by_contra! h'
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg h' (Complex.normSq_nonneg _))
  | one => exact by simp
  | mul x y hx _ hx' hy' =>
    rw [Complex.mul_re,generated_real hr hx,zero_mul,sub_zero]
    exact mul_pos hx' hy'

theorem signed_iff (h : Coordinates L q f B) :
    (∀ y∈L,y.im=0) ↔ (∀ i,(q i).im=0) ∧ (f=1 ∨ f=2) := by
  constructor
  · intro hr
    refine ⟨fun i => generated_real hr (h.free i),?_⟩
    let τ := Complex.exp (2*Real.pi*Complex.I/f)
    have hp : IsPrimitiveRoot τ f := Complex.isPrimitiveRoot_exp _ h.pos.ne'
    have hc := Complex.conj_eq_iff_im.mpr (generated_real hr (h.roots τ hp.pow_eq_one))
    apply (Nat.dvd_prime Nat.prime_two).mp
    apply (hp.pow_eq_one_iff_dvd 2).mp
    have he := Complex.mul_conj τ
    rwa [hc,←sq,Complex.normSq_eq_norm_sq,hp.norm'_eq_one h.pos.ne',one_pow,
      Complex.ofReal_one] at he
  rintro ⟨hr,hf⟩ x hx
  obtain ⟨b,_,τ,hτ,rfl⟩ := h.cover _ hx
  have hs : τ^2=1 := by
    rcases hf with rfl|rfl
    · rw [pow_one] at hτ
      rw [hτ,one_pow]
    exact hτ
  have hq : (mono q b).im=0 := by rw [mono_real hr,Complex.ofReal_im]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp [hq]

theorem positive_iff (h : Coordinates L q f B) :
    ((∀ y∈L,y.im=0) ∧ ∀ y∈L,0<y.re) ↔
      (∀ i,(q i).im=0) ∧ (∀ i,0<(q i).re) ∧ f=1 := by
  constructor
  · rintro ⟨hr,hp⟩
    obtain ⟨hq,hf⟩ := (signed_iff h).mp hr
    refine ⟨hq,fun i => generated_positive hr hp (h.free i),?_⟩
    rcases hf with he|he
    · exact he
    have hn : (-1:ℂ)∈generated L := h.roots _ (by rw [he]; norm_num)
    have := generated_positive hr hp hn
    norm_num at this
  rintro ⟨hr,hp,rfl⟩
  refine ⟨(signed_iff h).mpr ⟨hr,.inl rfl⟩,?_⟩
  intro x hx
  obtain ⟨b,_,τ,hτ,rfl⟩ := h.cover _ hx
  rw [pow_one] at hτ
  rw [hτ,one_mul]
  exact (mono_positive hr hp _).2

end Toric.Volume

end ComplexGap


end Directions.Critical
