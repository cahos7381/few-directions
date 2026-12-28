module

public import Directions.Conic.LoomSparse

/-!
At almost every crossing in a large counterexample there is an
arbitrarily long ordered extension on the outside of one endpoint.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n L : ℕ}
    {x y z : ℂ} {e : ℂ × ℂ} {d : Bool} {E : Finset (ℂ × ℂ)}

theorem meeting_compose (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (h : meeting P i j x y) (g : meeting P i j y z) : meeting P i j x z := by
  have hij : i ≤ j := h.2.1.trans h.2.2.le
  obtain ⟨h₀,h₁⟩ := (meeting_iff hp hx hy hij).mp h
  obtain ⟨h₂,h₃⟩ := (meeting_iff hp hy hz hij).mp g
  exact (meeting_iff hp hx hz hij).mpr ⟨h₀.trans h₂,h₃.trans h₁⟩

theorem faced_compose (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (h : faced P i j d x y) (g : faced P i j d y z) : faced P i j d x z := by
  cases d
  · exact meeting_compose hp hz hy hx g h
  exact meeting_compose hp hx hy hz h g

theorem faced_ne (h : faced P i j d x y) : x ≠ y := by
  cases d
  · exact ne_of_apply_ne _ (show meeting P i j y x from h).1.ne'
  exact ne_of_apply_ne _ (show meeting P i j x y from h).1.ne

def Clique (P : Finset ℂ) (i j : ℕ) (A : Finset ℂ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → i ≤ tick P x y ∧ tick P x y < j

theorem faced_tick (h : faced P i j d x y) : i ≤ tick P x y ∧ tick P x y < j := by
  cases d
  · rw [tick_symm]
    exact (show meeting P i j y x from h).2
  exact (show meeting P i j x y from h).2

theorem clique_step (hc : Clique P i j U) (h : ∀ y ∈ U, faced P i j d y x) :
    Clique P i j (insert x U) := by
  intro y hy z hz hne
  rcases mem_insert.mp hy with hy|hy
  · rw [hy] at hne ⊢
    rw [tick_symm]
    exact faced_tick (h _ ((mem_insert.mp hz).resolve_left hne.symm))
  rcases mem_insert.mp hz with hz|hz
  · rw [hz]
    exact faced_tick (h _ hy)
  exact hc _ hy _ hz hne

def before (P : Finset ℂ) (i j : ℕ) (d : Bool) (x : ℂ) :=
  P.powerset.filter fun U => Clique P i j U ∧ ∀ y ∈ U, faced P i j d y x

def height (P : Finset ℂ) (i j : ℕ) (d : Bool) (x : ℂ) :=
  (before P i j d x).sup card

theorem attaining (P : Finset ℂ) (i j : ℕ) (d : Bool) (x : ℂ) :
    ∃ U ∈ before P i j d x, height P i j d x = U.card := by
  apply exists_mem_eq_sup
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Clique]⟩⟩

theorem height_step (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (h : faced P i j d x y) : height P i j d x < height P i j d y := by
  obtain ⟨U,hu,he⟩ := attaining P i j d x
  obtain ⟨hu,hc,hf⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hu
  have hv : insert x U ∈ before P i j d y := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),clique_step hc hf,?_⟩
    intro z hz
    rcases mem_insert.mp hz with hz|hz
    · rwa [hz]
    exact faced_compose hp (hs hz) hx hy (hf _ hz) h
  have hne : x ∉ U := fun hx => faced_ne (hf x hx) rfl
  apply lt_of_lt_of_le _ (le_sup (f:=card) hv)
  rw [he,card_insert_of_notMem hne]
  omega

def tier (P : Finset ℂ) (i j : ℕ) (d : Bool) (a : ℕ) :=
  P.filter fun x => height P i j d x = a

theorem tier_still (hp : Regular P) (i j : ℕ) (d : Bool) (a : ℕ) :
    still P (tier P i j d a) i j := by
  intro x hx y hy hne ht
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  have hh (u v) (hu : u ∈ P) (hv : v ∈ P)
      (ha : meeting P i j u v) : height P i j d u ≠ height P i j d v := by
    cases d
    · exact (height_step hp hv hu (d:=false) ha).ne'
    exact (height_step hp hu hv (d:=true) ha).ne
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hne) with hl|hl
  · exact hh _ _ hx hy ⟨hl,ht⟩ (h₁.trans h₂.symm)
  rw [tick_symm] at ht
  exact hh _ _ hy hx ⟨hl,ht⟩ (h₂.trans h₁.symm)

theorem catalog {α : Type*} [Inhabited α] {S : Finset α}
    (g : α → Finset ℂ × Finset ℂ)
    (h : ∀ a ∈ S, (g a).1 ⊆ P ∧ (g a).2 ⊆ P ∧
      still P (g a).1 i j ∧ still P (g a).2 i j)
    (hw : ∑ a ∈ S, ((g a).1.card + (g a).2.card) ≤ w*P.card)
    (hc : ∀ e ∈ E, ∃ a ∈ S, e.1 ∈ (g a).1 ∧ e.2 ∈ (g a).2) :
    Screen P i j w E := by
  refine ⟨S.image g,?_,?_,?_⟩
  · have hh (f) (hf : f ∈ S.image g) : ∃ a ∈ S, g a = f := mem_image.mp hf
    choose! z hz he using hh
    apply le_trans _ hw
    apply sum_le_sum_of_injOn z _ (image_subset_iff.mpr hz) _ (fun _ _ _ => Nat.zero_le _)
    · intro f hf f' hf' e
      rw [←he _ hf,←he _ hf',e]
    intro f hf
    rw [he _ hf]
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact h _ ha
  intro e he
  obtain ⟨a,ha,h₁,h₂⟩ := hc e he
  exact ⟨g a,mem_image_of_mem g ha,h₁,h₂⟩

theorem tiers_count (P : Finset ℂ) (i j : ℕ) (d : Bool) (k : ℕ) :
    (∑ a ∈ range k, (tier P i j d a).card) ≤ P.card := by
  unfold tier
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le .. 

theorem matrix (hp : Regular P)
    (hc : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧
      height P i j true e.1 < k ∧ height P i j false e.2 < k) :
    Screen P i j (2*k) E := by
  let g := fun z : ℕ × ℕ => (tier P i j true z.1,tier P i j false z.2)
  apply catalog (S:=range k ×ˢ range k) g
  · exact fun z _ => ⟨filter_subset ..,filter_subset ..,tier_still hp _ _ _ _,tier_still hp _ _ _ _⟩
  · rw [sum_add_distrib,sum_product,sum_product_right]
    simp only [g,sum_const,card_range,smul_eq_mul,← mul_sum]
    linarith only [Nat.mul_le_mul_left k (tiers_count P i j true k),
      Nat.mul_le_mul_left k (tiers_count P i j false k)]
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc _ he
  exact ⟨(_, _),mem_product.mpr ⟨mem_range.mpr h₃,mem_range.mpr h₄⟩,
    mem_filter.mpr ⟨h₁,rfl⟩,mem_filter.mpr ⟨h₂,rfl⟩⟩

def Exterior (P : Finset ℂ) (i j k : ℕ) (x y : ℂ) :=
  ∃ U ⊆ P, k ≤ U.card ∧ Clique P i j U ∧
    ((∀ z ∈ U, meeting P i j z x) ∨ (∀ z ∈ U, meeting P i j y z))

theorem exterior_clique (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hm : meeting P i j x y) (he : Exterior P i j k x y) :
    ∃ T ⊆ P, k+2 ≤ T.card ∧ x ∈ T ∧ y ∈ T ∧ Clique P i j T ∧
      ((∀ z ∈ T, z.re ≤ x.re ∨ z = y) ∨ (∀ z ∈ T, y.re ≤ z.re ∨ z = x)) := by
  obtain ⟨U,hs,hn,hc,hl|hr⟩ := he
  · have ha (z) (hz : z ∈ U) := meeting_compose hp (hs hz) hx hy (hl _ hz) hm
    have h₀ := clique_step (d:=true) hc hl
    have h₁ : ∀ z ∈ insert x U, meeting P i j z y := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hm
      exact ha _ hz
    refine ⟨insert y (insert x U),insert_subset hy (insert_subset hx hs),?_,
      mem_insert_of_mem (mem_insert_self ..),mem_insert_self ..,
      clique_step (d:=true) h₀ h₁,.inl ?_⟩
    · have hu : x ∉ U := fun h => (hl _ h).1.false
      have hv : y ∉ insert x U := fun h => (h₁ _ h).1.false
      rw [card_insert_of_notMem hv,card_insert_of_notMem hu]
      omega
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact .inr rfl
    rcases mem_insert.mp hz with rfl|hz
    · exact .inl le_rfl
    exact .inl (hl _ hz).1.le
  have ha (z) (hz : z ∈ U) := meeting_compose hp hx hy (hs hz) hm (hr _ hz)
  have h₀ := clique_step (d:=false) hc hr
  have h₁ : ∀ z ∈ insert y U, meeting P i j x z := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hm
    exact ha _ hz
  refine ⟨insert x (insert y U),insert_subset hx (insert_subset hy hs),?_,mem_insert_self ..,
    mem_insert_of_mem (mem_insert_self ..),clique_step (d:=false) h₀ h₁,.inr ?_⟩
  · have hu : y ∉ U := fun h => (hr _ h).1.false
    have hv : x ∉ insert y U := fun h => (h₁ _ h).1.false
    rw [card_insert_of_notMem hv,card_insert_of_notMem hu]
    omega
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact .inr rfl
  rcases mem_insert.mp hz with rfl|hz
  · exact .inl le_rfl
  exact .inl (hr _ hz).1.le

theorem small_tiers (hp : Regular P) (hs : E ⊆ pairs P)
    (h : ∀ e ∈ E, ¬Exterior P i j k e.1 e.2) :
    Screen P i j (2*k) E := by
  apply matrix hp
  intro e he
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (hs he)).1
  refine ⟨hx,hy,?_,?_⟩
  · by_contra! hn
    obtain ⟨U,hu,heq⟩ := attaining P i j true e.1
    obtain ⟨hu,hc,hl⟩ := mem_filter.mp hu
    exact h e he ⟨U,mem_powerset.mp hu,hn.trans_eq heq,hc,.inl hl⟩
  by_contra! hn
  obtain ⟨U,hu,heq⟩ := attaining P i j false e.2
  obtain ⟨hu,hc,hr⟩ := mem_filter.mp hu
  exact h e he ⟨U,mem_powerset.mp hu,hn.trans_eq heq,hc,.inr hr⟩

def groupOf (P : Finset ℂ) (L : ℕ) (e : ℂ × ℂ) := tick P e.1 e.2 / L

def boundedOutside (P : Finset ℂ) (L k : ℕ) := (pairs P).filter fun e =>
  ¬Exterior P (groupOf P L e*L) ((groupOf P L e+1)*L) k e.1 e.2

theorem group_slice (he : e ∈ slice P E L b) : groupOf P L e = b := by
  have ht := (mem_filter.mp (mem_inter.mp he).2).2
  exact Nat.div_eq_of_lt_le ht.1 ht.2

theorem outside_enclosed (hp : Regular P) (L k : ℕ) :
    Enclosed P (boundedOutside P L k) L (2*k) := by
  intro b
  apply small_tiers hp (inter_subset_left.trans (filter_subset ..))
  intro e he
  have hh := (mem_filter.mp (mem_inter.mp he).1).2
  rw [group_slice he] at hh
  exact hh

theorem outside_extensions (hd : 2 ≤ D) (hq : 0 < q) (k : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
        q*(boundedOutside P L k).card < P.card^2 := by
  obtain ⟨L,N,hl,hu⟩ := sparse hd hq (2*k)
  exact ⟨L,N,hl,fun P hp hn hm he =>
    hu P hp hn hm he _ (filter_subset ..) (outside_enclosed hp _ _)⟩
end Directions.Wiring.Sectors
