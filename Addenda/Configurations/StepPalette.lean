module

public import Addenda.Configurations.StepRays

/-!
# Exact cross-direction count with one rational radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B X T : Finset ℂ} {p q x y u v z c t : ℂ} {n D h m k : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

def extra (A : Finset ℂ) (k : ℕ) := (A.erase 1 ×ˢ spoke k).image jointRay

theorem spoke_unit (hp : p ∈ spoke k) : p ≠ 0 ∧ p ≠ 1 := by
  have h := spoke_info hp
  exact ⟨fun e => by have := h.2.1;simp [e] at this,fun e => h.1.ne (by rw [e,norm_one])⟩

theorem Sector.populated (a : Sector A h) : OneLayer (A.erase 1) h := by
  apply OneLayer.of_dense a.pos ((erase_subset ..).trans a.sub)
  have := card_erase_add_one a.first
  have := a.dense
  omega

theorem Sector.old (a : Sector A h) :
    roots h ⊆ crossCodes (marked A k) (reverseCap (marked A k)) := by
  intro d hd
  have hn : -d ∈ codes (A.erase 1) := by
    rw [a.populated.dirs]
    exact mem_image.mpr ⟨d,hd,neg_one_mul _⟩
  obtain ⟨x,hx,y,hy,hne,he⟩ := mem_codes.mp hn
  have h₁ := a.populated.sub hx
  have h₂ := a.populated.sub hy
  rw [code_chord (roots_unit a.pos h₁) (roots_unit a.pos h₂) hne,neg_inj] at he
  refine mem_cross.mpr ⟨x,mem_union_left _ (mem_erase.mp hx).2,-y,reverse_mem.mpr ?_,
    not_neg a.pos a.odd h₁ h₂,?_⟩
  · rw [neg_neg]
    exact .inr ⟨(mem_erase.mp hy).1,mem_union_left _ (mem_erase.mp hy).2⟩
  rwa [sub_neg_eq_add,code_sum a.pos a.odd h₁ h₂]

theorem Sector.added (a : Sector A h) :
    extra A k ⊆ crossCodes (marked A k) (reverseCap (marked A k)) := by
  intro d hd
  obtain ⟨⟨x,p⟩,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hp⟩ := mem_product.mp hx
  have ht : x ∈ marked A k := mem_union_left _ (mem_erase.mp hx).2
  have hu : -p ∈ reverseCap (marked A k) := reverse_mem.mpr (by
    rw [neg_neg];exact .inr ⟨(spoke_unit hp).2,mem_union_right _ hp⟩)
  refine mem_cross.mpr ⟨x,ht,-p,hu,fun e => disjoint_left.mp a.away ht (e.symm ▸ hu),?_⟩
  rw [sub_neg_eq_add]
  rfl

theorem Sector.contains (a : Sector A h) :
    crossCodes (marked A k) (reverseCap (marked A k)) ⊆ roots h ∪ extra A k := by
  have h₁ : (1:ℂ) ∈ roots h := a.sub a.first
  have hr (x : ℂ) (hx : x ≠ 0) (hc : conj x = x) : code x ∈ roots h ∪ extra A k := by
    rw [code,hc,div_self hx]
    exact mem_union_left _ h₁
  have hl (x) (hx : x ∈ A) (p) (hp : p ∈ spoke k) : code (x+p) ∈ roots h ∪ extra A k := by
    by_cases ht : x = 1
    · subst x
      apply hr
      · intro he
        have ht := (spoke_info hp).2.1
        rw [eq_neg_of_add_eq_zero_right he,neg_re,one_re] at ht
        linarith
      rw [map_add,map_one,(spoke_info hp).2.2]
    exact mem_union_right _ (mem_image.mpr
      ⟨(x,p),mem_product.mpr ⟨mem_erase.mpr ⟨ht,hx⟩,hp⟩,rfl⟩)
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_cross.mp hd
  rw [sub_eq_add_neg]
  have hz : x+ -y ≠ 0 := by rwa [←sub_eq_add_neg,sub_ne_zero]
  rcases reverse_mem.mp hy with hy|hy
  · rw [hy,add_zero]
    rcases mem_union.mp hx with hx|hx
    · rw [code_unit (a.norm hx),pow_two]
      exact mem_union_left _ (mul_mem_roots a.pos (a.sub hx) (a.sub hx))
    exact hr x (spoke_unit hx).1 (spoke_info hx).2.2
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy.2 with hm|hm
  · rw [code_sum a.pos a.odd (a.sub hx) (a.sub hm)]
    exact mem_union_left _ (mul_mem_roots a.pos (a.sub hx) (a.sub hm))
  · exact hl x hx _ hm
  · rw [add_comm];exact hl _ hm x hx
  exact hr _ hz (by rw [map_add,(spoke_info hx).2.2,(spoke_info hm).2.2])

theorem Sector.directions (a : Sector A h) (k : ℕ) :
    (crossCodes (marked A k) (reverseCap (marked A k))).card =
      h+(A.card-1)*k := by
  have hd : Disjoint (roots h) (extra A k) := by
    refine disjoint_left.mpr ?_
    intro d hd he
    obtain ⟨⟨x,p⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hp⟩ := mem_product.mp hx
    exact a.fresh hx hp hd
  rw [Subset.antisymm a.contains (union_subset a.old a.added), card_union_of_disjoint hd,
    card_roots a.pos,extra,card_image_of_injOn a.inject,card_product,spoke_card,
    card_erase_of_mem a.first]

end Duo

end Directions
