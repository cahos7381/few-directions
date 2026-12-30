module

public import Addenda.Counting.Corona28RunnerFrame

/-!
# Bijection with the primitive-word family

For the punctured first polygon, every permitted b-set is a transversal
of the forbidden-product involution. All points of the second polygon
are then forced by the size 3b of the square root.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {P Q D E S T : Finset ℂ} {h t k b : ℕ} {a g z d x y : ℂ}

theorem rider_tip (hs : E⊆roots (2*b)) (g : ℂ) :
    tip (rider g b E) 1 (2*b) = E := by
  ext z
  rw [tip,rider,root_layer_one,mem_inter,mem_union,mem_sdiff]
  exact ⟨fun h => h.1.resolve_left (fun hn => hn.2 h.2),fun h => ⟨.inr h,hs h⟩⟩

theorem rider_size (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hs : E⊆roots (2*b)) :
    (rider g b E).card=2*b+E.card := by
  have f : Frame 1 g (2*b) 2 := ⟨norm_one,hg,hi,by omega,by decide⟩
  have hs' : E⊆layer (2*b) 1 := by rwa [root_layer_one]
  rw [rider,card_union_of_disjoint (sdiff_disjoint.mono_right hs'),f.outside]
  omega

theorem rider_cut (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1)
    (s : Solution E (hole b d)) :
    Cut (rider g b E) 1 g (2*b) 2 ∧ rider g b E*rider g b E=runner g b d ∧
      (rider g b E).card=3*b := by
  have f : Frame 1 g (2*b) 2 := ⟨norm_one,hg,hi,by omega,by decide⟩
  have hs := ((solution_hole hb hd).mp s).1.sub
  have hs' : E⊆layer (2*b) 1 := by rwa [root_layer_one]
  have ht := f.budget_iff (Q:=rider g b E) (union_subset sdiff_subset (hs'.trans f.first_sub))
  have hm := hole_size hb (double_root hb hd)
  have hw := s.width
  have hn : (rider g b E).card=3*b := by rw [rider_size hb hg hi hs];omega
  have hc : Cut (rider g b E) 1 g (2*b) 2 := ht.mpr (by
    rw [hn,rider_tip hs,s.labels]
    omega)
  refine ⟨hc,?_,hn⟩
  rw [hc.products,rider_tip hs,s.labels,one_pow]
  rfl

theorem rider_solution (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1)
    (s : Solution E (hole b d)) : Solution (rider g b E) (runner g b d) := by
  obtain ⟨c,he,hn⟩ := rider_cut hb hg hi hd s
  exact ⟨c.unit,he,by have := runner_card hb hg hi hd;omega⟩

theorem primitive_nonempty (hb : 0<b) : (primitiveWords b).Nonempty := by
  classical
  refine ⟨{1},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (one_mem_roots hb)),?_⟩⟩
  intro z _ hz
  simpa using hz 1 (mem_singleton_self 1)

theorem hole_has_solution (hb : 0<b) (hd : d^b= -1) :
    ∃ E:Finset ℂ, Solution E (hole b d) := by
  have hp := card_pos.mpr (primitive_nonempty hb)
  rw [←decoded_count hb hd] at hp
  obtain ⟨E,hE⟩ := card_pos.mp hp
  exact ⟨E,(in_catalogue (hole_unit hb d) (hole_odd hb (double_root hb hd))).mp hE⟩

theorem forbidden_bound (hb : 0<b) (hd : d^b= -1) (hs : E⊆roots (2*b))
    (he : E*E=hole b d) : E.card≤b := by
  have hm := double_root hb hd
  have hh : 0<2*b := by omega
  have ht : E.image (d/·)⊆roots (2*b) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [div_eq_mul_inv]
    exact mul_mem_roots hh hm (inv_mem_roots hh (hs hx))
  have hh' : Disjoint E (E.image (d/·)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    have hc := mul_mem_mul hz hx
    rw [he,div_mul_cancel₀ _ (unit_ne (roots_unit hh (hs hx)))] at hc
    exact (mem_erase.mp hc).1 rfl
  have hc := card_le_card (union_subset hs ht)
  rw [card_union_of_disjoint hh',card_image_of_injective _ (reflect_injective (unit_ne (roots_unit hh hm))),
    card_roots hh] at hc
  omega

theorem runner_solution (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1)
    (s : Solution Q (runner g b d)) :
    ∃ E:Finset ℂ, Solution E (hole b d) ∧ rider g b E=Q := by
  obtain ⟨E,hE⟩ := hole_has_solution hb hd
  obtain ⟨c,hc,_⟩ := rider_cut hb hg hi hd hE
  have hr := runner_rigid hb hg hi hd
  rw [←hc] at hr
  have hm : (Q*Q).card<2*Q.card := by rw [s.labels,s.width];omega
  obtain ⟨q,hq⟩ := c.fixed_stack ⟨b,by omega⟩ hr s.unit hm (hc.trans s.labels.symm)
  rw [rider_tip ((solution_hole hb hd).mp hE).1.sub,hE.labels] at hq
  have hs : tip Q 1 (2*b) ⊆ roots (2*b) := by rw [←root_layer_one];exact inter_subset_right
  have ht := forbidden_bound hb hd hs hq
  have hn := q.point_count
  have hq' := s.width
  have hp := runner_card hb hg hi hd
  have ht' : (tip Q 1 (2*b)).card=b := by omega
  refine ⟨tip Q 1 (2*b),⟨q.tip_unit,hq,by have := hole_size hb (double_root hb hd);omega⟩,?_⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [rider_size hb hg hi hs];omega)
  intro z hz
  by_cases he : z∈layer (2*b) 1
  · exact mem_union_right _ (mem_inter.mpr ⟨hz,he⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨q.sub hz,he⟩)

end Directions.Corona
