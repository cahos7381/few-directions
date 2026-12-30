module

public import Lift30.Background.Rigidity.PrismSlice

/-!
# Projection to a complete choice of signs and the run obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

def shadow (S : Finset ℂ) (d : ℕ) := S.image (·^d)
def choices (S : Finset ℂ) (d : ℕ) := shadow S d \ {1,-1}

theorem choices_mem : z∈choices S d ↔ (∃ x∈S, x^d=z) ∧ z^2≠1 := by
  rw [choices,shadow,mem_sdiff,mem_insert,mem_singleton,mem_image,Ne,sq_eq_one_iff]

namespace Pair
variable (f : Pair S r d δ)
include f

theorem base (hz : z∈choices S d) : z∈sides r := by
  obtain ⟨⟨x,hx,rfl⟩,ht⟩ := choices_mem.mp hz
  exact sides_mem.mpr ⟨f.label (f.sub hx),ht⟩

theorem slice : Slice (choices S d) r := by
  have hs : choices S d⊆sides r := fun _ hz => f.base hz
  have ha (z) (hz : z∈choices S d) : z⁻¹∉choices S d := by
    obtain ⟨⟨x,hx,rfl⟩,ht⟩ := choices_mem.mp hz
    intro hb
    obtain ⟨⟨y,hy,he⟩,-⟩ := choices_mem.mp hb
    have hi : x⁻¹∈S := (f.constant (f.sub hy)
      (by rw [he,inv_pow,ne_eq,inv_eq_one];exact ht)
      (by rw [inv_pow,he])).mpr hy
    have hv := f.forbid _ hx _ hi (.inl (mul_inv_cancel₀ (unit_ne (f.border.unit _ hx))))
    apply ht
    rw [←pow_mul,mul_comm,pow_mul,sq,show x*x=x*x⁻¹ by rw [←hv],
      mul_inv_cancel₀ (unit_ne (f.border.unit _ hx)),one_pow]
  apply (slice_iff f.width hs ha).mpr
  intro z hz
  obtain ⟨hz',ht⟩ := sides_mem.mp hz
  obtain ⟨x,hx,rfl⟩ := get_root f.width f.pos hz'
  by_cases hm : x∈S
  · exact .inl (choices_mem.mpr ⟨⟨x,hm,rfl⟩,ht⟩)
  have hh := f.border.flip f.first hx hm
  rw [one_div] at hh
  exact .inr (choices_mem.mpr ⟨⟨_,hh,inv_pow ..⟩,(sides_mem.mp (inverse_side f.width hz)).2⟩)

theorem shadow_size : (shadow S d).card=r+1 := by
  have ht : ({1,-1} : Finset ℂ)⊆shadow S d := by
    refine insert_subset_iff.mpr ⟨mem_image.mpr ⟨1,f.one,one_pow _⟩,?_⟩
    exact singleton_subset_iff.mpr (mem_image.mpr ⟨-1,f.anti,f.odd.neg_one_pow⟩)
  have hh := card_sdiff_add_card_eq_card ht
  change (choices S d).card+_= _ at hh
  rw [f.slice.size,card_pair (by norm_num)] at hh
  have := f.width
  omega

theorem recovered (hy : (y^d)^2≠1) : y∈S ↔ y^d∈choices S d := by
  refine ⟨fun h => choices_mem.mpr ⟨⟨_,h,rfl⟩,hy⟩,?_⟩
  intro he
  obtain ⟨⟨x,hx,hx'⟩,-⟩ := choices_mem.mp he
  exact (f.constant (f.sub hx) (by rwa [hx']) hx'.symm).mpr hx

theorem unique (h : Pair T r d δ) (he : choices S d=choices T d) : S=T := by
  ext z
  by_cases hh : (z^d)^2=1
  · exact f.core h hh
  rw [f.recovered hh,h.recovered hh,he]

end Pair

end Turn.Rim

end Directions
