module

public import Addenda.Asymptotics.BadAvailable

/-!
# A pole radius distinguishes the available contacts up to antipodes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

open Chord

theorem point_neg (u x : ℂ) : point u (-x) = -point u x := by
  rw [point,neg_mul,neg_re,inv_neg,neg_smul,point]

theorem model_neg (h : ℕ) (u x : ℂ) : model h u (-x) = model h u x := by
  rw [model,point_neg,Twin.config,neg_neg,insert_comm]
  rfl

theorem also (hh : 0 < h) (hv : Even h) (hx : x ∈ available h u) : -x ∈ available h u := by
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨Moving.neg_root hh hv hr,?_⟩
  intro he
  obtain ⟨_,p,hp,ho,hc,ht,y,hy,z,hz,hne,hs⟩ := mem_filter.mp he
  have ht' := ht.neg
  rw [neg_neg] at ht'
  apply hn
  refine mem_filter.mpr ⟨hr,-p,neg_ne_zero.mpr hp,by rwa [norm_neg],by rwa [code_neg],
    ht',-y,Moving.neg_root hh hv hy,-z,Moving.neg_root hh hv hz,neg_inj.not.mpr hne,?_⟩
  unfold Through at hs ⊢
  rw [map_neg]
  linear_combination -hs

theorem projection (hh : 0 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (hx : x ∈ roots h) (hy : y ∈ roots h)
    (he : (x*conj u).re = (y*conj u).re) : x = y := by
  obtain ⟨hc,h₁,hq⟩ := tangent hh hv hu hp hx
  have h₂ := (tangent hh hv hu hp hy).2.1
  have he' : point u x = point u y := by rw [point,point,he]
  rw [←he'] at h₂
  by_contra hne
  have ht := h₁.code_eq h₂ hne (norm_pos_iff.mp (zero_lt_one.trans hq))
  exact hp (by rw [←hc,ht];exact mul_mem_roots hh hx hy)

theorem radius (hh : 0 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (he : ‖point u x‖ = ‖point u y‖) :
    x = y ∨ x = -y := by
  rw [point,point,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_inv,abs_inv] at he
  have ht := inv_injective (mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) he)
  rcases abs_eq_abs.mp ht with h|h
  · exact Or.inl (projection hh hv hu hp hx hy h)
  exact Or.inr (projection hh hv hu hp hx (Moving.neg_root hh hv hy) (by rwa [neg_mul,neg_re]))


theorem same_radius (hh : 7 ≤ h) (hp : ‖p‖ ≠ 1)
    (he : affineClass (Twin.config h p) = affineClass (Twin.config h q)) : ‖p‖ = ‖q‖ := by
  have h₀ : 0 < h := by omega
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have ht : ∀ x ∈ Twin.config h q, x=q ∨ x= -q ∨ ‖x‖=1 := by
    intro x hx
    rcases Twin.mem.mp hx with e|e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    exact Or.inr (Or.inr (roots_unit h₀ e))
  have a := pole_iso (Twin.sub (h := h) (p := p)) (by rw [card_roots h₀];omega)
    (fun _ hx => roots_unit h₀ hx) ht hF
  have h₁ := a.norm p
  have h₂ := ht (F p) (hF ▸ mem_image_of_mem F (Twin.pos_mem (h := h) (p := p)))
  rcases h₂ with e|e|e
  · rw [←h₁,e]
  · rw [←h₁,e,norm_neg]
  exact (hp (h₁.symm.trans e)).elim

def cl (h : ℕ) (u x : ℂ) := affineClass (model h u x)

theorem iff_antipodes (hh : 7 ≤ h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) :
    cl h u x = cl h u y ↔ x = y ∨ x = -y := by
  have h₀ : 0 < h := by omega
  refine ⟨fun he => radius h₀ hv hu hp hx hy (same_radius hh (tangent h₀ hv hu hp hx).2.2.ne' he),?_⟩
  rintro (rfl|rfl)
  · rfl
  rw [cl,cl,model_neg]

end Tangencies

end Trace

end Directions
