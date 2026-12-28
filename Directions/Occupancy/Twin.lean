module

public import Directions.Occupancy.PairedFull

/-!
# The regular polygon with two opposite tangent intersections

Among sets with a linear-sized convex subset and at most 2n-5 directions,
this is the only other possibility besides an ellipse with its centre.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

variable {h C : ℕ} {p x y : ℂ} {P V : Finset ℂ}

namespace Twin

def config (h : ℕ) (p : ℂ) := insert (-p) (insert p (roots h))

structure Valid (h : ℕ) (p : ℂ) : Prop where
  size : 2 < h
  even : Even h
  off : ‖p‖ ≠ 1
  general : General (config h p)
  contacts : ∃ t ∈ roots h, ∃ u ∈ roots h, t ≠ u ∧ Touch p t ∧ Touch p u

theorem mem : x ∈ config h p ↔ x = -p ∨ x = p ∨ x ∈ roots h := by
  simp only [config,mem_insert]

theorem sub : roots h ⊆ config h p := fun _ hx => mem.mpr (Or.inr (Or.inr hx))

theorem pos_mem : p ∈ config h p := mem.mpr (Or.inr (Or.inl rfl))

theorem neg_mem : -p ∈ config h p := mem.mpr (Or.inl rfl)

namespace Valid

theorem pos (v : Valid h p) : 0 < h := lt_trans (by decide) v.size

theorem outside (v : Valid h p) : 1 < ‖p‖ := by
  obtain ⟨t,ht,_,_,_,ht',_⟩ := v.contacts
  exact ht'.outside (roots_unit v.pos ht) v.off

theorem nz (v : Valid h p) : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans v.outside)

theorem not_mem (v : Valid h p) : p ∉ roots h := fun hx => v.off (roots_unit v.pos hx)

theorem neg_not_mem (v : Valid h p) : -p ∉ insert p (roots h) := by
  intro h
  rcases mem_insert.mp h with e|e
  · exact v.nz (neg_eq_self.mp e)
  exact v.off (by rw [←norm_neg];exact roots_unit v.pos e)

theorem card (v : Valid h p) : (config h p).card = h+2 := by
  rw [config,card_insert_of_notMem v.neg_not_mem,card_insert_of_notMem v.not_mem,card_roots v.pos]

theorem regular (v : Valid h p) : OneLayer (roots h) h := by
  exact OneLayer.of_dense v.pos (Subset.refl _) (by rw [card_roots v.pos]; have := v.size;omega)

theorem neg (v : Valid h p) (hx : x ∈ roots h) : -x ∈ roots h := by
  rwa [mem_roots v.pos,v.even.neg_pow,←mem_roots v.pos]

theorem dirs (v : Valid h p) : codes (roots h) = roots h := by
  rw [v.regular.dirs,←neg_roots]
  exact eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx => v.neg hx))
    (card_image_of_injective _ neg_injective).ge

theorem axis (v : Valid h p) : code p ∈ roots h := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  rw [ht'.code_eq hu' hn v.nz]
  exact mul_mem_roots v.pos ht hu

theorem codes_eq (v : Valid h p) : codes (config h p) = roots h ∪ (roots h).image (fan p) := by
  rw [config,codes_insert v.neg_not_mem,codes_insert v.not_mem,v.dirs,union_eq_left]
  apply image_subset_iff.mpr
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · rw [fan,code_sub_swap,pole_code v.nz]
    exact mem_union_left _ v.axis
  rw [←Filling.neg_fan]
  exact mem_union_right _ (mem_image_of_mem _ (v.neg hx))

theorem direction_count (v : Valid h p) : (lines (config h p)).card+6 = 2*(config h p).card := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  have hk (x) (hx : x ∈ roots h) (hh : Touch p x) :
      fan p x ∈ roots h ∩ (roots h).image (fan p) := by
    refine mem_inter.mpr ⟨?_,mem_image_of_mem _ hx⟩
    rw [hh.fan_eq (roots_unit v.pos hx) v.off]
    exact v.neg (mul_mem_roots v.pos hx hx)
  have hi := v.general.fan_injective pos_mem sub v.not_mem
  have hb : 1 < (roots h ∩ (roots h).image (fan p)).card :=
    one_lt_card.mpr ⟨_,hk _ ht ht',_,hk _ hu hu',fun e => hn (hi ht hu e)⟩
  have he := card_union_add_card_inter (roots h) ((roots h).image (fan p))
  have hlow := one_layer_external v.general sub pos_mem v.off v.pos v.regular
  rw [card_image_of_injOn hi,card_roots v.pos,←v.codes_eq] at he
  rw [card_roots v.pos] at hlow
  rw [v.card,card_lines]
  omega

end Valid

end Twin

theorem Outlying.twin (ho : Outlying P p h) (hg : General P)
    (hn : 10^6 ≤ P.card) (hm : (lines P).card + 5 ≤ 2*P.card) :
    P = Twin.config h p ∧ Twin.Valid h p := by
  obtain ⟨he,hz,hs⟩ := ho.symmetric hg (by omega) hm
  have hu : onCircle P ⊆ P := filter_subset ..
  have hl : ∀ x ∈ onCircle P, -x ∈ onCircle P := fun x hx =>
    mem_filter.mpr ⟨hs _ (hu hx),by rw [norm_neg,onCircle_unit _ x hx]⟩
  have hsize := ho.size_nonzero hz
  have hsub := ho.regular.size ho.pos
  rw [card_lines] at hm
  obtain ⟨ha,hc⟩ := paired_full hg hu ho.mem (hs _ ho.mem) ho.nz ho.off ho.pos he
    ho.regular (by omega) hl
  have heq : P = Twin.config h p := by
    apply Subset.antisymm
    · intro x hx
      by_cases hy : x ∈ onCircle P
      · exact Twin.sub (ha ▸ hy)
      have ht := ho.other (mem_sdiff.mpr ⟨hx,hy⟩)
      simp only [mem_insert,mem_singleton] at ht
      exact Twin.mem.mpr (by rcases ht with e|e|e
                             · exact (hz (e ▸ hx)).elim
                             · exact Or.inr (Or.inl e)
                             · exact Or.inl e)
    exact insert_subset (hs _ ho.mem) (insert_subset ho.mem (ha ▸ hu))
  rw [ha] at hc
  exact ⟨heq, by exact ⟨by omega,he,ho.off,heq ▸ hg,hc⟩⟩

theorem disc_or_twin (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hg : General P)
    (hm : (lines P).card + 5 ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    EllipseOrCentre P ∨ ∃ (F : PlaneMap) (h : ℕ) (p : ℂ),
      P.image F = Twin.config h p ∧ Twin.Valid h p := by
  obtain ⟨F,hF⟩ := alternatives hc hn hg (by omega) hs hv ha
  have hg' := hg.image_affine F
  have hn' : 10^6 ≤ (P.image F).card := by
    rw [card_image_of_injective _ F.injective]
    exact (sevenThreshold_large hc).trans hn
  have hm' : (lines (P.image F)).card + 5 ≤ 2*(P.image F).card := by
    rwa [card_lines_affine,card_image_of_injective _ F.injective]
  rcases hF.five hg' (by omega) hm' with hd | ⟨p,h,ho,_⟩
  · exact Or.inl ⟨F,fun _ hx => hd _ (mem_image_of_mem _ hx)⟩
  exact Or.inr ⟨F,h,p,ho.twin hg' hn' hm'⟩

end Directions
