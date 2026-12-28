module

public import Directions.Conic.LoomWhole

/-!
Many simultaneous exchanges in a complete rectangle give an interval
of true projections. An omitted row or column can be restored using
the initial and final orders of the two teams.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U T W : Finset ℂ} {i j t k u r : ℕ} {a b c d x y z : ℂ}
    {G : Finset (ℂ × ℂ)}

def safe (P : Finset ℂ) (i j : ℕ) :=
  (teamR P i j).filter fun x => ∀ z ∈ mixed P i j, ¬meeting P i j x z

theorem safe_sub (P : Finset ℂ) (i j : ℕ) : safe P i j ⊆ P :=
  (filter_subset ..).trans (filter_subset ..)

theorem safe_still (hp : Regular P) (i j : ℕ) : still P (safe P i j) i j :=
  (teamR_still hp i j).mono (filter_subset ..)

theorem safe_extend (hp : Regular P) (hz : z ∈ P) (h : z ∉ teamL P i j)
    (ha : A ⊆ safe P i j) : still P (insert z A) i j := by
  by_cases hh : z ∈ teamR P i j
  · exact (teamR_still hp _ _).mono (insert_subset hh (ha.trans (filter_subset ..)))
  have hm : z ∈ mixed P i j := mem_filter.mpr ⟨hz,hh,h⟩
  have hn (x) (hx : x ∈ A) (h₀ : x ≠ z)
      (h₁ : i ≤ tick P x z ∧ tick P x z < j) : False := by
    obtain ⟨hr,hx'⟩ := mem_filter.mp (ha hx)
    rcases lt_or_gt_of_ne (hp.re_ne (mem_filter.mp hr).1 hz h₀) with hl|hl
    · exact hx' _ hm ⟨hl,h₁⟩
    rw [tick_symm] at h₁
    exact (mem_filter.mp hr).2 ⟨z,hz,hl,h₁⟩
  intro x hx y hy hne ht
  rcases mem_insert.mp hx with hx|hx
  · rw [hx] at hne ht
    rw [tick_symm] at ht
    exact hn y ((mem_insert.mp hy).resolve_left hne.symm) hne.symm ht
  rcases mem_insert.mp hy with hy|hy
  · rw [hy] at hne ht
    exact hn x hx hne ht
  exact safe_still hp _ _ _ (ha hx) _ (ha hy) hne ht

theorem held (hp : Regular P) (ha : A ⊆ P) (hs : still P A i j)
    (hx : x ∈ A) (hy : y ∈ A) (hit : i ≤ t) (htj : t ≤ j)
    (h : place P t x ≤ place P t y) :
    place P i x ≤ place P i y ∧ place P j x ≤ place P j y := by
  have he : place P i x ≤ place P i y := le_of_not_gt fun hn =>
    h.not_gt (still_lt hp ha hs hy hx hn hit htj)
  exact ⟨he,still_le hp ha (hit.trans htj) hs hx hy he⟩

theorem between_teams (hp : Regular P) (ha : A ⊆ safe P i j) (hb : B ⊆ teamL P i j)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i j x y)
    (ha₀ : a ∈ A) (ha₁ : c ∈ A) (hb₀ : b ∈ B) (hb₁ : d ∈ B)
    (hit : i ≤ t) (htj : t ≤ j) (hz : z ∈ P)
    (h₀ : place P t a ≤ place P t z) (h₁ : place P t z ≤ place P t c)
    (h₂ : place P t b ≤ place P t z) (h₃ : place P t z ≤ place P t d) :
    z ∈ hull P A B i j := by
  have h₄ := ha.trans (safe_sub P i j)
  have h₅ : B ⊆ P := hb.trans (filter_subset ..)
  have h₆ (x) (hx : x ∈ A) (y) (hy : y ∈ B) :=
    (meeting_iff hp (h₄ hx) (h₅ hy) (hit.trans htj)).mp (hc x hx y hy)
  by_cases hl : z ∈ teamL P i j
  · apply mem_union_right _
    have hu := held hp (filter_subset ..) (teamL_still hp i j) (hb hb₀) hl hit htj h₂
    have hv := held hp (filter_subset ..) (teamL_still hp i j) hl (hb hb₁) hit htj h₃
    refine mem_filter.mpr ⟨hz,fun x hx => ?_⟩
    exact (meeting_iff hp (h₄ hx) hz (hit.trans htj)).mpr
      ⟨(h₆ _ hx _ hb₀).1.trans_le hu.1,hv.2.trans_lt (h₆ _ hx _ hb₁).2⟩
  apply mem_union_left _
  have hs := safe_extend hp hz hl ha
  have hu := held hp (insert_subset hz h₄) hs (mem_insert_of_mem ha₀)
    (mem_insert_self ..) hit htj h₀
  have hv := held hp (insert_subset hz h₄) hs (mem_insert_self ..)
    (mem_insert_of_mem ha₁) hit htj h₁
  refine mem_filter.mpr ⟨hz,fun y hy => ?_⟩
  exact (meeting_iff hp hz (h₅ hy) (hit.trans htj)).mpr
    ⟨hv.1.trans_lt (h₆ _ ha₁ _ hy).1,(h₆ _ ha₀ _ hy).2.trans_le hu.2⟩

def windows (P : Finset ℂ) (t : ℕ) (b c : ℂ) :=
  P.filter fun z => place P t b ≤ place P t z ∧ place P t z ≤ place P t c

theorem window_span (hp : Regular P) (t : ℕ) (b c : ℂ) :
    ∃ α, Set.InjOn (level α) ↑P ∧ Span P (windows P t b c) α := by
  obtain ⟨α,h⟩ := hp.ordered t
  have he (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hl : level α x ≤ level α y) :
      place P t x ≤ place P t y :=
    le_of_not_gt fun hh => hl.not_gt ((h y hy x hx).mp ((rank_lt_iff hp hy hx).mp hh))
  refine ⟨α,?_,filter_subset ..,?_⟩
  · intro x hx y hy hh
    exact hp.place_inj t hx hy ((he _ hx _ hy hh.le).antisymm (he _ hy _ hx hh.ge))
  intro x hx y hy z hz h₁ h₂
  obtain ⟨hx,hx₁,_⟩ := mem_filter.mp hx
  obtain ⟨hy,_,hy₂⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hz,hx₁.trans (he _ hx _ hz h₁),(he _ hz _ hy h₂).trans hy₂⟩

def sameTime (P A B : Finset ℂ) (t : ℕ) :=
  (A ×ˢ B).filter fun e => tick P e.1 e.2=t

theorem synced (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i j x y)
    (hn : 0 < A.card * B.card) :
    ∃ t, i ≤ t ∧ t < j ∧ A.card*B.card ≤ (j-i)*(sameTime P A B t).card := by
  let f := fun e : ℂ × ℂ => tick P e.1 e.2
  have hm : Set.MapsTo f ↑(A ×ˢ B) ↑(Ico i j) := by
    intro e he
    obtain ⟨hx,hy⟩ := mem_product.mp he
    exact mem_Ico.mpr (hc _ hx _ hy).2
  have hne : (Ico i j).Nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A ×ˢ B).card by rwa [card_product])
    exact ⟨_,hm he⟩
  obtain ⟨t,ht,hh⟩ := (Ico i j).exists_max_image (fun t => (sameTime P A B t).card) hne
  have hs := fiber_count (g:=f) hm hh
  rw [card_product,Nat.card_Ico] at hs
  exact ⟨t,(mem_Ico.mp ht).1,(mem_Ico.mp ht).2,hs⟩

theorem swap_team (hp : Regular P) (ha : A ⊆ safe P i j) (hb : B ⊆ teamL P i j)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i j x y)
    {e : ℂ × ℂ} (he : e ∈ sameTime P A B t) :
    e.1 ∈ A ∧ e.2 ∈ B ∧ Edge P t e.1 e.2 ∧ place P t e.2=place P t e.1 + 1 := by
  obtain ⟨he,h⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp he
  have hl := (hc _ hx _ hy).1
  have hh : Edge P t e.1 e.2 :=
    ⟨safe_sub _ _ _ (ha hx),(mem_filter.mp (hb hy)).1,ne_of_apply_ne _ hl.ne,h⟩
  exact ⟨hx,hy,hh,(hp.right_step hh hl).2.2⟩

theorem cut_interval (hp : Regular P) (ha : A ⊆ safe P i j) (hb : B ⊆ teamL P i j)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i j x y)
    (hn : 0 < A.card * B.card) :
    ∃ W α, Set.InjOn (level α) ↑P ∧ Span P W α ∧ W ⊆ hull P A B i j ∧
      ∀ M : Finset ℂ,
        A.card*B.card ≤ (j-i)*((A ∩ M).card+(W \ M).card+1) ∧
        A.card*B.card ≤ (j-i)*((B ∩ M).card+(W \ M).card+1) := by
  obtain ⟨t,hit,htj,hsize⟩ := synced hc hn
  let S := sameTime P A B t
  have ne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hsize))
  obtain ⟨e,he,hmin⟩ := S.exists_min_image (fun e => place P t e.1) ne
  obtain ⟨f,hf,hmax⟩ := S.exists_max_image (fun e => place P t e.1) ne
  have swap (g) (hg : g ∈ S) := swap_team hp ha hb hc hg
  obtain ⟨he₁,he₂,he₃,he₄⟩ := swap e he
  obtain ⟨hf₁,hf₂,hf₃,hf₄⟩ := swap f hf
  obtain ⟨α,hα,hw⟩ := window_span hp t e.2 f.1
  let W := windows P t e.2 f.1
  refine ⟨W,α,hα,hw,?_,?_⟩
  · intro z hz
    obtain ⟨hz,hl,hr⟩ := mem_filter.mp hz
    exact between_teams hp ha hb hc he₁ hf₁ he₂ hf₂ hit htj.le hz
      (by omega) hr hl (by omega)
  intro M
  constructor
  · have hu : S.card ≤ (insert e.1 ((A ∩ M) ∪ (W \ M))).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro g hg
        obtain ⟨ha',_,h₃,_⟩ := swap g hg
        by_cases hh : g.1=e.1
        · exact mem_insert.mpr (.inl hh)
        apply mem_insert_of_mem
        by_cases hm : g.1 ∈ M
        · exact mem_union_left _ (mem_inter.mpr ⟨ha',hm⟩)
        have hgt : place P t e.1 < place P t g.1 :=
          (hmin g hg).lt_of_ne fun h => hh (hp.place_inj _ h₃.fst he₃.fst h.symm)
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨h₃.fst,by omega,hmax g hg⟩,hm⟩)
      intro u hu v hv h
      have h₁ := (swap u hu).2.2.1
      have h₂ := (swap v hv).2.2.1
      rw [h] at h₁
      exact Prod.ext h (hp.unique h₁ h₂)
    exact hsize.trans (Nat.mul_le_mul_left _
      (hu.trans ((card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) 1))))
  have hu : S.card ≤ (insert f.2 ((B ∩ M) ∪ (W \ M))).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro g hg
      obtain ⟨_,hb',h₃,h₄⟩ := swap g hg
      by_cases hh : g.2=f.2
      · exact mem_insert.mpr (.inl hh)
      apply mem_insert_of_mem
      by_cases hm : g.2 ∈ M
      · exact mem_union_left _ (mem_inter.mpr ⟨hb',hm⟩)
      have hge : place P t e.1 ≤ place P t g.1 := hmin g hg
      have hgf : place P t g.1 ≤ place P t f.1 := hmax g hg
      have hne : place P t g.2 ≠ place P t f.2 := fun h => hh
        (hp.place_inj _ h₃.snd hf₃.snd h)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨h₃.snd,by omega,by omega⟩,hm⟩)
    intro u hu v hv h
    have h₁ := (swap u hu).2.2.1.flip
    have h₂ := (swap v hv).2.2.1.flip
    rw [h] at h₁
    exact Prod.ext (hp.unique h₁ h₂) h
  exact hsize.trans (Nat.mul_le_mul_left _
    (hu.trans ((card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) 1))))
end Directions.Wiring.Sectors
