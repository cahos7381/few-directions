module

public import Directions.Conic.DuoVertex

/-!
# All directions between two disjoint deformed polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Third

variable {h : ℕ} {x y z d : ℂ} {r : ℝ} {A B T S P : Finset ℂ}

theorem code_sum (hh : 0 < h) (ho : Odd h) (hx : x ∈ roots h) (hy : y ∈ roots h) :
    code (x+y) = x*y := by
  rw [←sub_neg_eq_add,code_chord (roots_unit hh hx) (by rw [norm_neg];exact roots_unit hh hy)
    (not_neg hh ho hx hy),mul_neg,neg_neg]

theorem old_sub (hh : 0 < h) (ho : Odd h) (hb : B ⊆ A)
    (hl : OneLayer B h) (T : Finset ℂ) (r : ℝ) :
    roots h ⊆ crossCodes (front A T r) (rear B T r) := by
  intro d hd
  have hn : -d ∈ codes B := by
    rw [hl.dirs]
    exact mem_image.mpr ⟨d,hd,neg_one_mul _⟩
  obtain ⟨x,hx,y,hy,hne,he⟩ := mem_codes.mp hn
  have h₁ := hl.sub hx
  have h₂ := hl.sub hy
  rw [code_chord (roots_unit hh h₁) (roots_unit hh h₂) hne,neg_inj] at he
  refine mem_cross.mpr ⟨x,mem_union_left _ (hb hx),-y,mem_insert_of_mem
    (mem_image_of_mem (-·) (show y ∈ front B T r from mem_union_left _ hy)),
    not_neg hh ho h₁ h₂,?_⟩
  rwa [sub_neg_eq_add,code_sum hh ho h₁ h₂]

theorem new_sub (ha : A ⊆ roots h) (ht : T ⊆ roots h)
    (hh : 0 < h) (hr : 0 < r) (hl : r < 1) (B : Finset ℂ) :
    (A ×ˢ T).image (mixed r) ⊆ crossCodes (front A T r) (rear B T r) := by
  intro d hd
  obtain ⟨⟨x,t⟩,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,ht'⟩ := mem_product.mp hx
  have hm : r • t ∈ front B T r := mem_union_right _ (mem_image_of_mem (r • ·) ht')
  refine mem_cross.mpr ⟨x,mem_union_left _ hx,-(r • t),mem_insert_of_mem
    (mem_image_of_mem (-·) hm),?_,by rw [sub_neg_eq_add];rfl⟩
  exact fun he => distance (roots_unit hh (ha hx)) (roots_unit hh (ht ht')) hr hl
    (by rw [he,neg_add_cancel])

theorem diagonal (hr : 0 < r) (x : ℂ) : mixed r (x,x) = code x := by
  change code (x+r • x) = _
  rw [show x+r • x = (1+r) • x by rw [add_smul,one_smul],code_smul _ (by positivity)]

theorem separate_new (hh : 0 < h) (ho : Odd h) (hr : 0 < r)
    (ha : A ⊆ roots h) (ht : T ⊆ roots h) (hd : Disjoint A T)
    (hi : Set.InjOn (mixed r) ↑(roots h ×ˢ roots h)) :
    Disjoint (roots h) ((A ×ˢ T).image (mixed r)) := by
  apply disjoint_left.mpr
  intro d h h'
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h'
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h₀ := square_all hh ho
  obtain ⟨z,hz,he⟩ := mem_image.mp (h₀.symm ▸ h : mixed r (x,y) ∈ (roots _).image code)
  have he' := hi (mem_product.mpr ⟨hz,hz⟩) (mem_product.mpr ⟨ha hx,ht hy⟩)
    ((diagonal hr z).trans he)
  have hxy : x = y := (Prod.mk.inj he').1.symm.trans (Prod.mk.inj he').2
  exact disjoint_left.mp hd hx (hxy.symm ▸ hy)


theorem palette (hh : 0 < h) (ho : Odd h) (hr : 0 < r) (hl : r < 1)
    (ha : A ⊆ roots h) (ht : T ⊆ roots h) (hb : B ⊆ A) (hg : OneLayer B h) :
    crossCodes (front A T r) (rear B T r) = roots h ∪ (A ×ˢ T).image (mixed r) := by
  refine Subset.antisymm ?_ (union_subset (old_sub hh ho hb hg T r) (new_sub ha ht hh hr hl B))
  intro d hd
  obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_cross.mp hd
  rcases mem_insert.mp hy with rfl|hy
  · rw [sub_zero]
    apply mem_union_left
    rcases mem_union.mp hx with hx|hx
    · exact (square_all hh ho) ▸ mem_image_of_mem code (ha hx)
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
    rw [code_smul _ hr.ne']
    exact (square_all hh ho) ▸ mem_image_of_mem code (ht ht')
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [sub_neg_eq_add]
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hw with hw|hw
  · rw [code_sum hh ho (ha hx) (hg.sub hw)]
    exact mem_union_left _ (mul_mem_roots hh (ha hx) (hg.sub hw))
  · obtain ⟨t,ht',rfl⟩ := mem_image.mp hw
    exact mem_union_right _ (mem_image.mpr ⟨(x,t),mem_product.mpr ⟨hx,ht'⟩,rfl⟩)
  · obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
    rw [add_comm]
    exact mem_union_right _ (mem_image.mpr ⟨(w,t),mem_product.mpr ⟨hb hw,ht'⟩,rfl⟩)
  obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  rw [←smul_add,code_smul _ hr.ne',code_sum hh ho (ht ht') (ht hu)]
  exact mem_union_left _ (mul_mem_roots hh (ht ht') (ht hu))

theorem palette_count (hh : 0 < h) (ho : Odd h) (hr : 0 < r) (hl : r < 1)
    (ha : A ⊆ roots h) (ht : T ⊆ roots h) (hb : B ⊆ A) (hg : OneLayer B h)
    (hd : Disjoint A T) (hi : Set.InjOn (mixed r) ↑(roots h ×ˢ roots h)) :
    (crossCodes (front A T r) (rear B T r)).card = h + A.card*T.card := by
  rw [palette hh ho hr hl ha ht hb hg,card_union_of_disjoint (separate_new hh ho hr ha ht hd hi),
    card_roots hh,card_image_of_injOn (hi.mono (coe_subset.mpr (product_subset_product ha ht))),
    card_product]

end Duo

end Directions
