module

public import Directions.NearMinimum.PhaseOrders
public import Directions.Occupancy.Shapes

/-!
# A canonical orientation for the full rim

Fix the first primitive 2N-th root as a missing product. Requiring
the selected rim to contain 1 then fixes the remaining global sign.
A template has N vertices and exactly h missing products.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Complex Symmetry

variable {N q h : ℕ} {S T B D : Finset ℂ} {p u x c : ℂ}

def target (N : ℕ) := exp (2*Real.pi*I/(2*N : ℕ))

theorem target_pow (hn : 0 < N) : (target N)^N = -1 :=
  half_neg (isPrimitiveRoot_exp _ (by omega)) hn

structure Template (S : Finset ℂ) (N h : ℕ) : Prop extends Marked S N (target N) where
  count : (holes S N).card = h

def templates (N h : ℕ) := stratum N (target N) h

theorem mem_templates : S ∈ templates N h ↔ Template S N h := by
  rw [templates,mem_stratum]
  exact ⟨fun ⟨hs,hc⟩ => ⟨hs,hc⟩,fun h => ⟨h.toMarked,h.count⟩⟩

theorem Template.properties (hS : Template S N h) : Odd h ∧ h ∣ N :=
  hS.count ▸ hS.order hS.gap

theorem Template.period (hS : Template S N h) : periods S N = roots h :=
  hS.toMarked.periods hS.count

theorem Template.stable (hS : Template S N h) (hc : c ∈ roots h) (hx : x ∈ S) :
    c*x ∈ S := (mem_filter.mp (hS.period.symm ▸ hc : c ∈ periods S N)).2 _ hx

theorem Template.fits (hS : Template S N h) (hd : D ⊆ S) (ht : 2*D.card+3 ≤ h) :
    ∃ T, Fits (S \ D) T (N/h) h := by
  obtain ⟨ho,hh⟩ := hS.properties
  have hm := hS.toMarked
  have hc := hS.count
  have he : N/h*h = N := Nat.div_mul_cancel hh
  have h' : Marked S (N/h*h) (target N) := by rw [he];exact hm
  obtain ⟨T,_,hT,hs⟩ := h'.down ho (by rw [he];exact hc)
  exact ⟨T,hT,ho,by rw [← hs]; exact sdiff_subset,by rw [← hs,Finset.sdiff_sdiff_eq_self hd];exact ht⟩

theorem HalfSet.orient (hs : HalfSet S N) (hp : p ∈ holes S N) :
    ∃ c ∈ roots (2*N), c^2*p = target N ∧ c⁻¹ ∈ S := by
  have hz := hs.nz hp
  have hn : 0 < N := by have := hs.pos;omega
  have hu : target N ≠ 0 := exp_ne_zero _
  obtain ⟨c,hc⟩ := root_exists (by decide : 0 < 2) (div_ne_zero hu hz)
  have hr : c ∈ roots (2*N) := by
    rw [mem_roots hs.twice,pow_mul,hc,div_pow,target_pow hn,hs.negative hp,div_self]
    exact neg_ne_zero.mpr one_ne_zero
  rcases hs.choice (inv_mem_roots hs.twice hr) with hv|hv
  · exact ⟨c,hr,by rw [hc,div_mul_cancel₀ _ hz],hv⟩
  exact ⟨-c,by rw [mem_roots hs.twice,(even_two_mul N).neg_pow];exact (mem_roots hs.twice).mp hr,
    by rw [neg_sq,hc,div_mul_cancel₀ _ hz],by rwa [inv_neg]⟩

theorem image_product (c : ℂ) (S : Finset ℂ) :
    S.image (c*·) * S.image (c*·) = (S*S).image (c^2*·) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,mul_mem_mul hx hy,by ring⟩
  intro hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hu
  exact mem_mul.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by ring⟩

theorem HalfSet.template (hs : HalfSet S N) (hc : (holes S N).card = h) (hh : 0 < h) :
    ∃ F : PlaneMap, F 0 = 0 ∧ Template (S.image F) N h := by
  obtain ⟨p,hp⟩ := card_pos.mp (hh.trans_eq hc.symm)
  obtain ⟨c,hr,hp',ht⟩ := hs.orient hp
  have hn := unit_ne (roots_unit hs.twice hr)
  let F := multiplyBy c hn
  refine ⟨F,by simp [F],?_⟩
  have hu : HalfSet (S.image F) N := by
    refine ⟨hs.even,hs.pos,image_subset_iff.mpr ?_,by rw [card_image_of_injective _ F.injective,hs.size],?_⟩
    · exact fun _ hx => mul_mem_roots hs.twice hr (hs.sub hx)
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hz'
    change c*y = -(c*x) at he
    rw [← mul_neg] at he
    exact hs.free _ hx ((mul_left_cancel₀ hn he) ▸ hy)
  have he : S.image F * S.image F = (S*S).image (c^2*·) := image_product c _
  refine ⟨⟨hu,mem_image.mpr ⟨_,ht,mul_inv_cancel₀ hn⟩,?_⟩,?_⟩
  · rw [holes,he,← hp']
    refine mem_sdiff.mpr ⟨mul_mem_roots hs.twice (by rw [pow_two];exact mul_mem_roots hs.twice hr hr)
      (mem_sdiff.mp hp).1,?_⟩
    intro hv
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hv
    exact (mem_sdiff.mp hp).2 ((mul_left_cancel₀ (pow_ne_zero _ hn) hx') ▸ hx)
  have hv := hu.sum
  rw [he,card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ hn))] at hv
  have := hs.sum
  omega

theorem Fits.template (hb : Fits B S q h) :
    ∃ F : PlaneMap, F 0 = 0 ∧ Template ((lift h S).image F) (q*h) h := by
  apply (hb.pattern.half.lift hb.odd).template _ hb.odd.pos
  rw [hb.pattern.half.holes_size hb.odd,hb.pattern.holes_card,one_mul]

end Phase

end Directions
