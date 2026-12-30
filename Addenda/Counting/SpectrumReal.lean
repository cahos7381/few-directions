module

public import Addenda.Counting.SpectrumExact

/-!
# The real plane as the conjugate graph, including vertical directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

variable {P : Finset ℂ} {p q r s : ℂ} {Z : ℂ → ℂ}

theorem conjugate_slope (p q : ℂ) :
    Gauge.slope id conj p q = (code (p-q))⁻¹ := by
  simp only [Gauge.slope,id,code,map_sub,inv_div]

theorem conjugate_dirs (P : Finset ℂ) : dirs P id conj = (codes P).image Inv.inv := by
  ext d
  rw [mem_dirs,present,mem_image]
  constructor
  · rintro ⟨p,hp,q,hq,hne,rfl⟩
    exact ⟨_,code_sub_mem hp hq hne,(conjugate_slope p q).symm⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨p,hp,q,hq,hne,rfl⟩ := mem_codes.mp ha
  exact ⟨p,hp,q,hq,hne,conjugate_slope p q⟩

theorem conjugate_m (P : Finset ℂ) : (dirs P id conj).card = (lines P).card := by
  rw [conjugate_dirs,card_image_of_injective _ inv_injective,card_lines]

theorem conjugate_clean (h : General P) (hn : 2<P.card) : Clean P id conj := by
  have hg (p) (hp : p∈P) (q) (hq : q∈P) (r) (hr : r∈P)
      (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) : wedge id conj p q r ≠ 0 := by
    intro he
    apply h p hp q hq r hr hpq hpr hqr
    apply (collinear_iff_code hpq hpr).mpr
    unfold code
    rw [div_eq_div_iff ((map_ne_zero (conj : ℂ →+* ℂ)).mpr (sub_ne_zero.mpr (Ne.symm hpq)))
      ((map_ne_zero (conj : ℂ →+* ℂ)).mpr (sub_ne_zero.mpr (Ne.symm hpr))),map_sub,map_sub]
    exact sub_eq_zero.mp he
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hn
  exact ⟨⟨i,hi,j,hj,k,hk,hg i hi j hj k hk hij hik hjk⟩,Function.injective_id.injOn,hg⟩

def keeps (P : Finset ℂ) (Z : ℂ → ℂ) (D : Finset ℂ) :=
  ∀ i∈P, ∀ j∈P, ∀ k∈P, ∀ l∈P, ∀ t : ℝ, k≠l →
    code (k-l) ∉ D → i-j=t • (k-l) → Z i-Z j=t • (Z k-Z l)

theorem keeps.complex (h : keeps P Z D) : retains P id conj Z (D.image Inv.inv) := by
  intro p hp q hq r hr s hs t hrs hd h₀
  obtain ⟨he,he'⟩ := h₀
  change p-q=t*(r-s) at he
  rw [← map_sub,← map_sub,he,map_mul] at he'
  have ht := mul_right_cancel₀ ((map_ne_zero (conj : ℂ →+* ℂ)).mpr (sub_ne_zero.mpr hrs)) he'
  have ht' : (↑t.re : ℂ) = t := by
    apply Complex.ext
    · simp
    have h₁ := congrArg Complex.im ht
    rw [conj_im] at h₁
    rw [ofReal_im]
    linarith
  have hg : code (r-s) ∉ D := by
    intro hc
    exact hd (mem_image.mpr ⟨_,hc,(conjugate_slope r s).symm⟩)
  have hu : p-q=t.re • (r-s) := by rw [real_smul,ht',he]
  rw [h p hp q hq r hr s hs t.re hrs hg hu,real_smul,ht']

end Spectrum

end Directions
