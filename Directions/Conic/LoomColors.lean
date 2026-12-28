module

public import Directions.Conic.LoomOne

/-!
For any bounded coloring varying from block to block, at both ends
of almost every crossing there are long chains in both horizontal
directions in the color of the corresponding endpoint.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n L H : ℕ}
    {x y z : ℂ} {e : ℂ × ℂ} {d : Bool} {E : Finset (ℂ × ℂ)}

    {α : Type*} {c : ℂ → α}

def coloredBefore (P : Finset ℂ) (i j H : ℕ) (c : ℂ → α) (d : Bool) (x : ℂ) :=
  (localBefore P i j H d x).filter fun U => ∀ z ∈ U, c z = c x

def cArm (P : Finset ℂ) (i j H : ℕ) (c : ℂ → α) (d : Bool) (x : ℂ) :=
  (coloredBefore P i j H c d x).sup card

theorem cArm_attaining (P : Finset ℂ) (i j H : ℕ) (c : ℂ → α) (d : Bool) (x : ℂ) :
    ∃ U ∈ coloredBefore P i j H c d x, cArm P i j H c d x = U.card := by
  apply exists_mem_eq_sup
  exact ⟨∅,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp [Clique]⟩,by simp⟩,by simp⟩⟩

theorem cArm_step (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (he : zone P i j H x = zone P i j H y) (hc : c x = c y) (h : faced P i j d x y) :
    cArm P i j H c d x < cArm P i j H c d y := by
  obtain ⟨U,hu,heq⟩ := cArm_attaining P i j H c d x
  obtain ⟨hu,hu''⟩ := mem_filter.mp hu
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hu,hcl,hf⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hu
  have hv : insert x U ∈ coloredBefore P i j H c d y := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx hs),clique_step hcl hf,?_⟩,?_⟩,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with hz|hz
      · rwa [hz]
      exact faced_compose hp (hs hz) hx hy (hf _ hz) h
    · intro z hz
      rcases mem_insert.mp hz with hz|hz
      · rwa [hz]
      exact (hu' _ hz).trans he
    intro z hz
    rcases mem_insert.mp hz with hz|hz
    · rwa [hz]
    exact (hu'' _ hz).trans hc
  have hne : x ∉ U := fun hx => faced_ne (hf x hx) rfl
  apply lt_of_lt_of_le _ (le_sup (f:=card) hv)
  rw [heq,card_insert_of_notMem hne]
  omega

def cLayer (P : Finset ℂ) (i j H : ℕ) (c : ℂ → α) (v : α × ℕ × Bool × ℕ) :=
  P.filter fun x => c x = v.1 ∧ zone P i j H x = v.2.1 ∧
    cArm P i j H c v.2.2.1 x = v.2.2.2

theorem cLayer_still (hp : Regular P) (i j H : ℕ) (c : ℂ → α) (v : α × ℕ × Bool × ℕ) :
    still P (cLayer P i j H c v) i j := by
  obtain ⟨l,a,d,b⟩ := v
  intro x hx y hy hne ht
  obtain ⟨hx,h₀,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨hy,h₅,h₃,h₄⟩ := mem_filter.mp hy
  have hh (u v) (hu : u ∈ P) (hv : v ∈ P) (hc : c u = c v)
      (he : zone P i j H u = zone P i j H v) (ha : meeting P i j u v) :
      cArm P i j H c d u ≠ cArm P i j H c d v := by
    cases d
    · exact (cArm_step hp hv hu he.symm hc.symm (d:=false) ha).ne'
    exact (cArm_step hp hu hv he hc (d:=true) ha).ne
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hne) with hl|hl
  · exact hh _ _ hx hy (h₀.trans h₅.symm) (h₁.trans h₃.symm) ⟨hl,ht⟩ (h₂.trans h₄.symm)
  rw [tick_symm] at ht
  exact hh _ _ hy hx (h₅.trans h₀.symm) (h₃.trans h₁.symm) ⟨hl,ht⟩ (h₄.trans h₂.symm)

def Supported (P : Finset ℂ) (i j H k : ℕ) (c : ℂ → α) (x : ℂ) :=
  ∀ d, k ≤ cArm P i j H c d x

theorem color_screen [Fintype α] (hp : Regular P) (hij : i ≤ j) (hh : j-i < q*(H+1))
    (hc : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧
      (¬Supported P i j H k c e.1 ∨ ¬Supported P i j H k c e.2)) :
    OneScreen P i j (16*q*k*Fintype.card α) E := by
  let S := (univ : Finset α) ×ˢ (range (2*q) ×ˢ ((univ : Finset Bool) ×ˢ range k))
  let A := cLayer P i j H c
  let F := S.image fun v => (A v,P)
  let G := S.image fun v => (P,A v)
  have hs : S.card = Fintype.card α * (2*q*(2*k)) := by simp [S]
  have h : ∀ f ∈ F ∪ G, f.1 ⊆ P ∧ f.2 ⊆ P ∧ (still P f.1 i j ∨ still P f.2 i j) := by
    intro f hf
    rcases mem_union.mp hf with hf|hf
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      exact ⟨filter_subset ..,Subset.refl _,.inl (cLayer_still hp i j H c v)⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact ⟨Subset.refl _,filter_subset ..,.inr (cLayer_still hp i j H c v)⟩
  refine ⟨F ∪ G,?_,h,?_⟩
  · calc
      _ ≤ ∑ _ ∈ F ∪ G, (P.card+P.card) := sum_le_sum fun f hf =>
        Nat.add_le_add (card_le_card (h f hf).1) (card_le_card (h f hf).2.1)
      _ = (F ∪ G).card*(P.card+P.card) := sum_const_nat fun _ _ => rfl
      _ ≤ (S.card+S.card)*(P.card+P.card) := Nat.mul_le_mul_right _
        ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
      _ = _ := by rw [hs];ring
  have hv (z) (hz : z ∈ P) (hn : ¬Supported P i j H k c z) : ∃ v ∈ S, z ∈ A v := by
    unfold Supported at hn
    push Not at hn
    obtain ⟨d,hd⟩ := hn
    refine ⟨(c z,_,d,_),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_range.mpr (zone_lt hp hz hij hh),mem_product.mpr
        ⟨mem_univ d,mem_range.mpr hd⟩⟩⟩,mem_filter.mpr ⟨hz,rfl,rfl,rfl⟩⟩
  intro e he
  obtain ⟨h₁,h₂,h₃|h₃⟩ := hc _ he
  · obtain ⟨v,hv,hy⟩ := hv _ h₁ h₃
    exact ⟨(A v,P),mem_union_left _ (mem_image_of_mem _ hv),hy,h₂⟩
  obtain ⟨v,hv,hy⟩ := hv _ h₂ h₃
  exact ⟨(P,A v),mem_union_right _ (mem_image_of_mem _ hv),h₁,hy⟩

theorem color_witness (h : Supported P i j H k c x) (d : Bool) :
    ∃ U ⊆ P, k ≤ U.card ∧ Clique P i j U ∧
      (∀ z ∈ U, faced P i j d z x) ∧ (∀ z ∈ U, zone P i j H z = zone P i j H x) ∧
      (∀ z ∈ U, c z = c x) := by
  obtain ⟨U,hu,heq⟩ := cArm_attaining P i j H c d x
  obtain ⟨hu,hu''⟩ := mem_filter.mp hu
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hu,hc,hf⟩ := mem_filter.mp hu
  exact ⟨U,mem_powerset.mp hu,(h d).trans_eq heq,hc,hf,hu',hu''⟩

theorem clique_join (h₁ : Clique P i j U) (h₂ : Clique P i j V)
    (h : ∀ u ∈ U, ∀ v ∈ V, meeting P i j u v) :
    Clique P i j (U ∪ V) := by
  intro u hu v hv hne
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact h₁ u hu v hv hne
  · exact (h u hu v hv).2
  · rw [tick_symm]
    exact (h v hv u hu).2
  exact h₂ u hu v hv hne

def wing (T : Finset ℂ) (x : ℂ) (d : Bool) := T.filter fun y =>
  if d then y.re < x.re else x.re < y.re

structure Centered (P : Finset ℂ) (i j k : ℕ) (c : ℂ → α) (x : ℂ) (T : Finset ℂ) : Prop where
  sub : T ⊆ P
  mem : x ∈ T
  many : ∀ d, k ≤ (wing T x d).card
  mono : ∀ y ∈ T, c y = c x
  clique : Clique P i j T

theorem center_exists (hp : Regular P) (hx : x ∈ P) (h : Supported P i j H k c x) :
    ∃ T, Centered P i j k c x T ∧ ∀ z ∈ T, zone P i j H z = zone P i j H x := by
  obtain ⟨U,hu,hu₀,hu₁,hu₂,hu₃,hu₄⟩ := color_witness h true
  obtain ⟨V,hv,hv₀,hv₁,hv₂,hv₃,hv₄⟩ := color_witness h false
  have hm : ∀ u ∈ insert x U, ∀ v ∈ V, meeting P i j u v := by
    intro u h v h'
    rcases mem_insert.mp h with rfl|h
    · exact hv₂ _ h'
    exact meeting_compose hp (hu h) hx (hv h') (hu₂ _ h) (hv₂ _ h')
  let T := insert x U ∪ V
  refine ⟨T,⟨union_subset (insert_subset hx hu) hv,mem_union_left _ (mem_insert_self ..),?_,?_,
    clique_join (clique_step hu₁ hu₂) hv₁ hm⟩,?_⟩
  · intro d
    cases d
    · exact hv₀.trans (card_le_card (fun y hy => mem_filter.mpr
        ⟨mem_union_right _ hy,(show meeting P i j x y from hv₂ y hy).1⟩))
    exact hu₀.trans (card_le_card (fun y hy => mem_filter.mpr
      ⟨mem_union_left _ (mem_insert_of_mem hy),(show meeting P i j y x from hu₂ y hy).1⟩))
  · intro z hz
    rcases mem_union.mp hz with h|h
    · rcases mem_insert.mp h with rfl|h
      · rfl
      exact hu₄ z h
    exact hv₄ z h
  intro z hz
  rcases mem_union.mp hz with h|h
  · rcases mem_insert.mp h with rfl|h
    · rfl
    exact hu₃ z h
  exact hv₃ z h

theorem zone_close (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hij : i ≤ j) (hc : x ≠ y → i ≤ tick P x y ∧ tick P x y < j)
    (he : zone P i j H x = zone P i j H y) :
    place P i x ≤ place P i y + (H:ℤ) ∧ place P i y ≤ place P i x + (H:ℤ) ∧
    place P j x ≤ place P j y + (H:ℤ) ∧ place P j y ≤ place P j x + (H:ℤ) := by
  by_cases h : x=y
  · subst y;omega
  have h₀ := speed_eq hp hx hij
  have h₁ := speed_eq hp hy hij
  have h₂ := zone_step he
  have h₃ := zone_step he.symm
  have hh := hc h
  rcases lt_or_gt_of_ne (hp.re_ne hx hy h) with hl|hl
  · obtain ⟨h₄,h₅⟩ := (meeting_iff hp hx hy hij).mp ⟨hl,hh⟩
    omega
  rw [tick_symm] at hh
  obtain ⟨h₄,h₅⟩ := (meeting_iff hp hy hx hij).mp ⟨hl,hh⟩
  omega

def Mates (P : Finset ℂ) (i j k : ℕ) (c : ℂ → α) (x y : ℂ) :=
  ∃ A B, Centered P i j k c x A ∧ Centered P i j k c y B ∧
    ∀ a ∈ A, ∀ b ∈ B, meeting P i j a b

theorem mates_of_apart (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hij : i ≤ j) (he : Apart P i j (2*H) x y)
    (h₁ : Supported P i j H k c x) (h₂ : Supported P i j H k c y) :
    Mates P i j k c x y := by
  obtain ⟨A,ha,hA⟩ := center_exists hp hx h₁
  obtain ⟨B,hb,hB⟩ := center_exists hp hy h₂
  refine ⟨A,B,ha,hb,?_⟩
  intro a h₀ b h₃
  obtain ⟨_,h₄,h₅,_⟩ := zone_close hp hx (ha.sub h₀) hij
    (ha.clique _ ha.mem _ h₀) (hA a h₀).symm
  obtain ⟨h₆,_,_,h₇⟩ := zone_close hp hy (hb.sub h₃) hij
    (hb.clique _ hb.mem _ h₃) (hB b h₃).symm
  obtain ⟨h₈,h₉⟩ := he
  exact (meeting_iff hp (ha.sub h₀) (hb.sub h₃) hij).mpr (by omega)


end Directions.Wiring.Sectors
