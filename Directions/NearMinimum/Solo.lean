module

public import Directions.NearMinimum.SupportDelete

/-!
# One intersection of two tangents and the full polygon

No parity restriction on the step is needed for an odd polygon.
For even order the same configuration extends to opposite poles.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Chord Twin Apex

variable {h r : ℕ} {p x t u : ℂ}

def config (h : ℕ) (p : ℂ) := insert p (roots h)

structure Valid (h : ℕ) (p : ℂ) : Prop where
  size : 2 < h
  off : ‖p‖ ≠ 1
  general : General (config h p)
  contacts : ∃ t ∈ roots h, ∃ u ∈ roots h, t ≠ u ∧ Touch p t ∧ Touch p u

theorem sub : roots h ⊆ config h p := subset_insert ..

theorem pos_mem : p ∈ config h p := mem_insert_self ..

namespace Valid

theorem pos (v : Valid h p) : 0 < h := lt_trans (by decide) v.size

theorem outside (v : Valid h p) : 1 < ‖p‖ := by
  obtain ⟨t,ht,_,_,_,ht',_⟩ := v.contacts
  exact ht'.outside (roots_unit v.pos ht) v.off

theorem nz (v : Valid h p) : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans v.outside)

theorem not_mem (v : Valid h p) : p ∉ roots h := fun hx => v.off (roots_unit v.pos hx)

theorem card (v : Valid h p) : (config h p).card = h+1 := by
  rw [config,card_insert_of_notMem v.not_mem,card_roots v.pos]

theorem regular (v : Valid h p) : OneLayer (roots h) h := by
  exact OneLayer.of_dense v.pos (Subset.refl _) (by rw [card_roots v.pos];have := v.size;omega)

theorem injective (v : Valid h p) : Set.InjOn (fan p) ↑(roots h) :=
  v.general.fan_injective pos_mem sub v.not_mem

theorem both (v : Valid h p) (he : Even h) : Twin.Valid h p :=
  ⟨v.size,he,v.off,general_opposite v.pos he v.nz v.off v.injective,v.contacts⟩

theorem old_iff (v : Valid h p) (hx : x ∈ roots h) :
    fan p x ∈ codes (roots h) ↔ Touch p x := by
  rw [v.regular.dirs]
  constructor
  · intro hf
    have he : partner p x = x := by
      by_contra hne
      exact partner_missing v.general sub pos_mem v.not_mem
        (fun _ h => roots_unit v.pos h) hx hne (partner_mem v.pos hx hf)
    have e := incidence (roots_unit v.pos hx) (show x ≠ p from fun h => v.not_mem (h ▸ hx))
    rw [he] at e
    exact e
  intro ht
  rw [ht.fan_eq (roots_unit v.pos hx) v.off]
  exact mem_image.mpr ⟨_,mul_mem_roots v.pos hx hx,neg_one_mul _⟩

theorem direction_count (v : Valid h p) :
    (lines (config h p)).card+4 = 2*(config h p).card := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  have hi : 1 < (codes (roots h) ∩ (roots h).image (fan p)).card :=
    one_lt_card.mpr ⟨_,mem_inter.mpr ⟨(v.old_iff ht).mpr ht',mem_image_of_mem _ ht⟩,
      _,mem_inter.mpr ⟨(v.old_iff hu).mpr hu',mem_image_of_mem _ hu⟩,fun e => hn (v.injective ht hu e)⟩
  have hb := card_union_add_card_inter (codes (roots h)) ((roots h).image (fan p))
  have hl := one_layer_external v.general sub pos_mem v.off v.pos v.regular
  rw [card_image_of_injOn v.injective,v.regular.card v.pos,card_roots v.pos,←codes_insert v.not_mem] at hb
  rw [card_roots v.pos] at hl
  rw [v.card,card_lines,config]
  unfold config at hl
  omega

theorem inner_eq (v : Valid h p) : innerPoints (config h p) = Twin.arc h p := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  ext x
  constructor
  · intro hx
    have hn := inner_not_vertex hx
    rcases mem_insert.mp (mem_inner.mp hx).1 with rfl|hx
    · apply False.elim
      apply hn (furthest v.general pos_mem v.nz ?_)
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      rw [roots_unit v.pos hy]
      exact v.outside.le
    refine Twin.mem_arc.mpr ⟨hx,?_⟩
    by_contra! h
    have hu := roots_unit v.pos hx
    apply hn (vertex_axis v.general (sub hx) (unit_ne hu) ?_)
    intro y hy
    rw [unit_conj hu,one_re]
    rcases mem_insert.mp hy with rfl|hy
    · rwa [proj_swap]
    exact (abs_le.mp (abs_re_le_norm (y*conj x))).2.trans_eq
      (by rw [norm_mul,norm_conj,hu,roots_unit v.pos hy,one_mul])
  intro hx
  obtain ⟨hx,hd⟩ := Twin.mem_arc.mp hx
  refine mem_inner.mpr ⟨sub hx,?_⟩
  by_contra h
  exact behind ht' hu' hn (roots_unit v.pos ht) (roots_unit v.pos hu) (roots_unit v.pos hx)
    v.off hd pos_mem (sub ht) (sub hu) (v.general.vertex_of_not_interior (sub hx) h
      (v.general.hull_interior (by rw [v.card];have := v.size;omega)))

theorem even_inner (v : Valid h p) (he : Even h) : Even (innerPoints (config h p)).card := by
  have w := v.both he
  have h4 := w.four_dvd
  rw [w.inner_card,←v.inner_eq] at h4
  rw [Nat.even_iff];omega

end Valid

theorem exists_pole (a : Short h r) (he : Odd h ∨ Odd r) (hne : h ≠ 4*r) :
    Valid h (pole h r) := by
  refine ⟨a.size,a.radius.ne',?_,a.contacts⟩
  apply Filling.general_fan (fun _ hx => roots_unit a.pos hx)
  intro x hx y hy e
  by_contra hxy
  have hc := secant_of_fan a.radius.ne' (roots_unit a.pos hx) (roots_unit a.pos hy) hxy e
  by_cases h : Even h
  · exact no_secant a h (he.resolve_left (Nat.not_odd_iff_even.mpr h)) (fun e => (hne e).elim)
      hx hy hxy hc
  have ho := Nat.not_even_iff_odd.mp h
  rcases a.first.dichotomy a.last a.different hc hxy a.pos (one_mem_roots a.pos)
      (edge_pow a.pos r) hx hy with h'|⟨ht,_⟩
  · have eq := (mem_roots a.pos).mp hx
    rw [h',ho.neg_pow,(mem_roots a.pos).mp hy] at eq
    norm_num at eq
  rw [one_pow] at ht
  exact hne ((quarter_order a).mp (by linear_combination ht))

end Solo

end Directions
