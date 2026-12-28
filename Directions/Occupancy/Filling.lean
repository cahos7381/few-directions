module

public import Directions.Occupancy.Alternatives
public import Directions.Occupancy.PolarBound

/-!
# Restoring a missing vertex at a pair of opposite exceptions

When A lies in an even regular polygon and p,-p are present, either the
configuration is centrally symmetric, or a missing vertex can be inserted
next to p without introducing any new direction or a collinear triple.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Filling

variable {P A : Finset ℂ} {p x y t : ℂ} {h : ℕ}

theorem neg_fan (p t : ℂ) : fan p (-t) = fan (-p) t := by
  unfold fan
  rw [sub_neg_eq_add, ← code_neg (t+p), neg_add,sub_eq_add_neg]

theorem axis_excluded (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hx : x ∈ P) (hu : ‖x‖ = 1)
    (he : fan p (-x) = fan p x) : False := by
  have ha : p ≠ x := fun he => hpu (he.symm ▸ hu)
  have hb : -p ≠ x := fun he => hpu (by rw [← norm_neg,he,hu])
  apply hg _ hx _ hp _ hn ha.symm hb.symm (fun h => hp0 (neg_eq_self.mp h.symm))
  rw [collinear_iff_code ha.symm hb.symm,code_sub_swap,code_sub_swap (-p)]
  rw [neg_fan] at he
  exact he.symm

theorem project_sum (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (hp : ‖p‖ ≠ 1) (hne : x ≠ t)
    (he : fan p t = fan p x) :
    2 * ((t+x)*conj p).re = ‖t+x‖^2 := by
  have htp : t ≠ p := fun h => hp (h ▸ ht)
  have hxp : x ≠ p := fun h => hp (h ▸ hx)
  have hcol : Collinear ℝ ({t,p,x} : Set ℂ) := by
    rw [Set.insert_comm]
    exact (collinear_iff_code htp.symm hxp.symm).mpr he
  have hc := (collinear_iff_code htp hne.symm).mp hcol
  rw [code_sub_swap,code_chord hx ht hne,code,div_eq_iff
    (show conj (t-p) ≠ 0 by simpa only [map_ne_zero] using sub_ne_zero.mpr htp),map_sub] at hc
  have hi : p + x*t*conj p = t+x := by linear_combination -hc + x*unit_conj ht
  have h : ((2 * ((t+x)*conj p).re : ℝ) : ℂ) = ((‖t+x‖^2 : ℝ) : ℂ) := by
    rw [← add_conj, map_mul, starRingEnd_self_apply, ofReal_pow, ← Complex.mul_conj',map_add]
    linear_combination (conj t + conj x)*hi - x*conj p*unit_conj ht - t*conj p*unit_conj hx
  exact_mod_cast h

theorem no_centre (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) : 0 ∉ P := by
  intro h
  apply hg 0 h p hp (-p) hn hp0.symm (neg_ne_zero.mpr hp0).symm
    (fun he => hp0 (neg_eq_self.mp he.symm))
  rw [collinear_iff_code hp0.symm (neg_ne_zero.mpr hp0).symm,sub_zero,sub_zero,code_neg]

theorem exposed (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (ha : ∃ x ∈ A, -x ∉ A) :
    ∃ t, -t ∈ A ∧ t ∉ A ∧ ∀ x ∈ A, fan p t ≠ fan p x := by
  let T := A.filter (fun x => -x ∉ A)
  have hT : T.Nonempty := by
    obtain ⟨x,hx,hn⟩ := ha
    exact ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image (fun y => (y*conj p).re) hT
  obtain ⟨hy,hny⟩ := mem_filter.mp hy
  refine ⟨-y,by rwa [neg_neg],hny,?_⟩
  intro x hx he
  have hne : x ≠ -y := fun he => hny (he ▸ hx)
  have hne' : x ≠ y := fun he' => axis_excluded hg hp hn hp0 hpu (hs hy) (hu _ hy)
    (by rwa [he'] at he)
  have hnx : -x ∉ A := by
    intro h
    have hinj := hg.fan_injective hn hs (fun ht => hpu (by rw [← norm_neg,hu _ ht]))
    have h' : fan (-p) y = fan (-p) (-x) := by
      rw [← neg_fan,← neg_fan,neg_neg]
      exact he
    exact hne (by rw [hinj hy h h', neg_neg])
  have hl := hmax x (mem_filter.mpr ⟨hx,hnx⟩)
  have hc := project_sum (hu x hx) (by rw [norm_neg,hu _ hy]) hpu hne he
  rw [add_mul,neg_mul,add_re,neg_re] at hc
  have ht : 0 < ‖-y+x‖ := norm_pos_iff.mpr (by rwa [neg_add_eq_sub,sub_ne_zero])
  nlinarith

theorem general_fan (hu : ∀ t ∈ A, ‖t‖ = 1) (hi : Set.InjOn (fan p) ↑A) :
    General (insert p A) := by
  have hcol (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hpx : p ≠ x) (hpy : p ≠ y)
      (hxy : x ≠ y) : ¬ Collinear ℝ ({p,x,y} : Set ℂ) :=
    fun he => hxy (hi hx hy ((collinear_iff_code hpx hpy).mp he))
  intro x hx0 y hy0 z hz0 hxy hxz hyz
  rcases mem_insert.mp hx0 with rfl | hx
  · exact hcol _ ((mem_insert.mp hy0).resolve_left hxy.symm)
      _ ((mem_insert.mp hz0).resolve_left hxz.symm) hxy hxz hyz
  rcases mem_insert.mp hy0 with rfl | hy
  · rw [Set.insert_comm]
    exact hcol _ hx _ ((mem_insert.mp hz0).resolve_left hyz.symm) hxy.symm hyz hxz
  rcases mem_insert.mp hz0 with rfl | hz
  · rw [Set.pair_comm y,Set.insert_comm]
    exact hcol _ hx _ hy hxz.symm hyz.symm hxy
  rw [collinear_iff_code hxy hxz,code_chord (hu _ hy) (hu _ hx) hxy.symm,
    code_chord (hu _ hz) (hu _ hx) hxz.symm,neg_inj,mul_left_inj' (unit_ne (hu _ hx))]
  exact hyz

theorem enlarged (hh : 0 < h) (ha : OneLayer A h)
    (ht : t ∈ roots h) : OneLayer (insert t A) h := by
  have hs := insert_subset ht ha.sub
  refine ⟨hs,ha.dense.trans_le (Nat.mul_le_mul_left _ (card_le_card (subset_insert ..))),?_⟩
  refine Subset.antisymm ?_ (ha.dirs.symm.subset.trans (codes_mono (subset_insert ..)))
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rw [code_chord (roots_unit hh (hs hx)) (roots_unit hh (hs hy)) hne]
  exact mem_image.mpr ⟨_,mul_mem_roots hh (hs hx) (hs hy),neg_one_mul _⟩

theorem no_new_codes (hs : A ⊆ P) (ht : -t ∈ A) (ha : codes (insert t A) = codes A)
    (hp : p ∈ P) (hn : -p ∈ P) :
    codes (insert p (insert t A)) ⊆ codes P := by
  have hfan : ∀ x ∈ insert t A, x ≠ p → fan p x ∈ codes P := by
    intro x hx hne
    rcases mem_insert.mp hx with rfl | hx
    · rw [← neg_neg x,neg_fan]
      exact code_sub_mem (hs ht) hn (neg_inj.not.mpr hne)
    exact code_sub_mem (hs hx) hp hne
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rcases mem_insert.mp hx with rfl | hx₁
  · rw [code_sub_swap]
    exact hfan _ ((mem_insert.mp hy).resolve_left hne.symm) hne.symm
  rcases mem_insert.mp hy with rfl | hy
  · exact hfan _ hx₁ hne
  exact codes_mono hs (ha ▸ code_sub_mem hx₁ hy hne)

theorem asym_restore (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hs : A ⊆ P) (hh : 0 < h)
    (he : Even h) (ha : OneLayer A h) (hne : ∃ x ∈ A, -x ∉ A) :
    ∃ t, t ∉ A ∧ -t ∈ A ∧ OneLayer (insert t A) h ∧ General (insert p (insert t A)) ∧
      codes (insert p (insert t A)) ⊆ codes P := by
  have hu : ∀ t ∈ A, ‖t‖ = 1 := fun _ ht => roots_unit hh (ha.sub ht)
  obtain ⟨t,ht,ht',hfan⟩ := exposed hg hp hn hp0 hpu hs hu hne
  have htH := ha.sub ht
  rw [mem_roots hh,he.neg_pow,← mem_roots hh] at htH
  have hb := enlarged hh ha htH
  have hi : Set.InjOn (fan p) ↑(insert t A) := by
    intro x hx' y hy hxy
    rcases mem_insert.mp hx' with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · rfl
    · exact (hfan _ hy hxy).elim
    · exact (hfan _ hx hxy.symm).elim
    exact hg.fan_injective hp hs (fun h => hpu (hu _ h)) hx hy hxy
  have hg' := general_fan (fun _ hx => roots_unit hh (hb.sub hx)) hi
  exact ⟨t,ht',ht,hb,hg',no_new_codes hs ht (hb.dirs.trans ha.dirs.symm) hp hn⟩

theorem asym_bound (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hs : A ⊆ P) (hh : 0 < h)
    (he : Even h) (ha : OneLayer A h) (hne : ∃ x ∈ A, -x ∉ A) :
    2*A.card ≤ (codes P).card := by
  obtain ⟨t,ht',_,hb,hg',hs'⟩ := asym_restore hg hp hn hp0 hpu hs hh he ha hne
  have hm := one_layer_external hg' (subset_insert ..) (mem_insert_self ..) hpu hh hb
  have hl := card_le_card hs'
  rw [card_insert_of_notMem ht'] at hm
  omega

open Grid

theorem collision (ht : ‖t‖ = 1) (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1)
    (he : fan p t = fan (-p) x) (hne : t ≠ -x) : fan p t = t*x := by
  have ha : p ≠ t := fun h => hp (h.symm ▸ ht)
  have hb : p ≠ -x := fun h => hp (by rw [h,norm_neg,hx])
  rw [← neg_fan] at he
  have hcol : Collinear ℝ ({t,p,-x} : Set ℂ) := by
    rw [Set.insert_comm]
    exact (collinear_iff_code ha hb).mpr he
  have hc := (collinear_iff_code ha.symm hne).mp hcol
  rw [code_sub_swap p t,code_chord (by rw [norm_neg,hx]) ht hne.symm,
    neg_mul,neg_neg,mul_comm x t] at hc
  exact hc

/-- An old direction or its negative gives an incidence on the doubled polygon. -/
theorem few_root_directions {T : Finset ℂ} (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1)
    (hh : 0 < h) (ht : T ⊆ roots h) (hd : ∀ t ∈ T, fan p t ∈ roots h) :
    T.card ≤ 18 := by
  have h2 : 0 < 2*h := by omega
  have lift (x : ℂ) (hx : x ∈ roots h) : x ∈ roots (2*h) := by
    rw [mem_roots h2,mul_comm 2,pow_mul,(mem_roots hh).mp hx,one_pow]
  refine le_trans (card_le_card ?_) (Polar.all_bound h2 hp0 hpu)
  intro x hx
  refine mem_filter.mpr ⟨lift _ (ht hx),?_⟩
  rw [Chord.partner,div_eq_mul_inv]
  refine mul_mem_roots h2 ?_ (inv_mem_roots h2 (lift _ (ht hx)))
  rw [mem_roots h2,(even_two_mul h).neg_pow]
  exact (mem_roots h2).mp (lift _ (hd _ hx))

theorem odd_many (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hs : A ⊆ P) (ho : Odd h)
    (ha : OneLayer A h) (hle : 2*h < 3*A.card) (hc : 55 ≤ A.card) :
    21*A.card < 10*(codes P).card := by
  by_contra! hm
  have hh := ho.pos
  have hu : ∀ t ∈ A, ‖t‖ = 1 := fun _ ht => roots_unit hh (ha.sub ht)
  let F := DoubleFan.fresh A p ∩ DoubleFan.fresh A (-p)
  have hf : 4*A.card ≤ h+(codes P).card+F.card+4 :=
    DoubleFan.fresh_inter hg hs hp hn hpu (by rw [norm_neg]; exact hpu) hh ha
  let T := A.filter (fun t => fan p t ∈ F)
  have ht : T ⊆ A := filter_subset ..
  have ht' : F ⊆ T.image (fan p) := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp (mem_inter.mp hd).1).1
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hd⟩)
  have hT := (card_le_card ht').trans card_image_le
  have hd (t) (ht' : t ∈ T) : fan p t ∈ roots h := by
    have hl : fan p t ∈ F := (mem_filter.mp ht').2
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_sdiff.mp (mem_inter.mp hl).2).1
    have hne : t ≠ -x := by
      intro he'
      have hi := ha.sub (ht ht')
      rw [mem_roots hh,he',ho.neg_pow,(mem_roots hh).mp (ha.sub hx)] at hi
      norm_num at hi
    rw [collision (hu _ (ht ht')) (hu _ hx) hpu he.symm hne]
    exact mul_mem_roots hh (ha.sub (ht ht')) (ha.sub hx)
  have := few_root_directions hp0 hpu hh (ht.trans ha.sub) hd
  omega

theorem odd_bound (hg : General P) (hp : p ∈ P) (hn : -p ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hs : A ⊆ P) (ho : Odd h)
    (ha : OneLayer A h) (hle : 2*h < 3*A.card) (hc : 55 ≤ A.card) :
    2*A.card ≤ (codes P).card := by
  have := odd_many hg hp hn hp0 hpu hs ho ha hle hc
  omega

theorem centre_many (hg : General P) (hp : p ∈ P) (hz : 0 ∈ P)
    (hp0 : p ≠ 0) (hpu : ‖p‖ ≠ 1) (hs : A ⊆ P) (hh : 0 < h)
    (ha : OneLayer A h) (hle : 2*h < 3*A.card) (hc : 55 ≤ A.card) :
    21*A.card < 10*(codes P).card := by
  have hu : ∀ t ∈ A, ‖t‖ = 1 := fun _ ht => roots_unit hh (ha.sub ht)
  have hi := insert_subset hz hs
  have hs' := ha.large hh ((hg.mono hi).antipodeFree hu) hu
  let T := A.filter (fun t => fan p t ∈ codes (insert 0 A))
  have ht : T ⊆ A := filter_subset ..
  let B := A.filter (fun t => fan p t ∉ codes (insert 0 A))
  have hb : B ⊆ A := filter_subset ..
  have hf : B.image (fan p) ⊆ codes P \ codes (insert 0 A) := by
    refine image_subset_iff.mpr fun t h => mem_sdiff.mpr ⟨?_,(mem_filter.mp h).2⟩
    exact code_sub_mem (hs (hb h)) hp (fun he => hpu (he ▸ hu _ (hb h)))
  have hB := card_le_card hf
  rw [card_image_of_injOn (hg.fan_injective hp (hb.trans hs) (fun h => hpu (hu _ (hb h))))] at hB
  have hv := card_sdiff_add_card_eq_card (codes_mono hi)
  let U := T.filter (fun t => fan p t ∈ codes A)
  let W := T.filter (fun t => fan p t ∉ codes A)
  have hU : U ⊆ T := filter_subset ..
  have hW : W ⊆ T := filter_subset ..
  have h1 := Chord.overlap_bound (T := U) hg hs hp hpu hh ha.sub (hU.trans ht)
    (fun _ h => by rw [← ha.dirs]; exact (mem_filter.mp h).2)
  have hw : ∀ t ∈ W, fan p t ∈ roots h := by
    intro t ht'
    have hd := (mem_filter.mp (hW ht')).2
    rw [codes_centre hu] at hd
    exact squares_subset_roots hh ha.sub ((mem_union.mp hd).resolve_left (mem_filter.mp ht').2)
  have h2 := few_root_directions hp0 hpu hh ((hW.trans ht).trans ha.sub) hw
  have he : T.card+B.card = A.card := card_filter_add_card_filter_not _
  have he' : U.card+W.card = T.card := card_filter_add_card_filter_not _
  omega

end Filling

end Directions
