module

public import Lift30.Background.Rigidity.Escape28Contact

/-!
# From a family of crowded boxes to a one-sided stationary screen
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {μ : ℝ}
    {B L T i j k : ℕ}

theorem select_disjoint {α β : Type} {U : Finset β} {F : Finset α} {V : α → Finset β}
    (hs : ∀ e ∈ F, V e ⊆ U) (hv : ∀ e ∈ F, T < k*(V e).card) :
    ∃ A ⊆ F, A.card*T ≤ k*U.card ∧ ∀ f ∈ F, ∃ e ∈ A, ∃ z ∈ V e, z ∈ V f := by
  let X := F.powerset.filter fun (A : Finset α) => (A:Set α).PairwiseDisjoint V
  have hx : ∅ ∈ X := by simp [X]
  obtain ⟨A,ha,hm⟩ := X.exists_max_image card ⟨_,hx⟩
  obtain ⟨hs',hd⟩ := mem_filter.mp ha
  have ha' := mem_powerset.mp hs'
  refine ⟨A,ha',?_,?_⟩
  · have he := sum_le_sum fun e (h : e ∈ A) => (hv e (ha' h)).le
    rw [sum_const,smul_eq_mul,← mul_sum,← card_biUnion hd] at he
    exact he.trans (Nat.mul_le_mul_left _ (card_le_card
      (biUnion_subset.mpr fun e h => hs _ (ha' h))))
  intro f hf
  by_contra! h
  have hf' : f ∉ A := by
    intro he
    have hh : 0 < (V f).card := Nat.pos_of_ne_zero (by
      intro hh
      have := hv f hf
      simp [hh] at this)
    obtain ⟨z,hz⟩ := card_pos.mp hh
    exact h f he z hz hz
  have hg : insert f A ∈ X := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf ha'),?_⟩
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨hd,fun e he _ => Disjoint.symm (disjoint_left.mpr (fun z hz => h e he z hz))⟩
  have hc := hm _ hg
  rw [card_insert_of_notMem hf'] at hc
  omega

structure Ready (P : Finset ℂ) (B L T k : ℕ) (μ : ℝ) (e : ℂ × ℂ) : Prop where
  long : Long P B e
  ok : Window (slopeSet P) L T (radius B T) μ (angle e)
  crowded : T < k*(box P B T μ e).card

def cost (B : ℕ) := 2*(64*B^2+1)

def neighbours (E : Finset (ℂ × ℂ)) (P : Finset ℂ) (B T : ℕ) (μ : ℝ) (e : ℂ × ℂ) :=
  E.filter fun f => Touch P B T μ e f

def screenPair (E : Finset (ℂ × ℂ)) (P : Finset ℂ) (B T : ℕ) (μ : ℝ) (e : ℂ × ℂ) :=
  ((neighbours E P B T μ e).image Prod.fst,(neighbours E P B T μ e).image Prod.snd)

theorem tile (hp : Wiring.Regular P) (hb : 0 < B) (hP : Bounded P B)
    (hl : j ≤ i+L) (ht : 0 < T) (h : ∀ f ∈ E, Ready P B L T k μ f ∧ During P i j f)
    (he : e ∈ E) :
    let A := screenPair E P B T μ e
    A.1 ⊆ P ∧ A.2 ⊆ P ∧ still P A.1 i j ∧ A.1.card+A.2.card ≤ cost B*T := by
  let A := screenPair E P B T μ e
  obtain ⟨h₁,h₂⟩ := h e he
  have hx : A.1 ⊆ P := image_subset_iff.mpr fun _ hf =>
    (h _ (mem_filter.mp hf).1).1.long.fst
  have hy : A.2 ⊆ P := image_subset_iff.mpr fun _ hf =>
    (h _ (mem_filter.mp hf).1).1.long.snd
  have hs (f) (hf : f ∈ E) : |μ*(angle f-angle e)| ≤ T :=
    h₂.bound (h _ hf).2 hl h₁.ok (h _ hf).1.long.direction
  refine ⟨hx,hy,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    obtain ⟨hf,ht₁⟩ := mem_filter.mp hf
    obtain ⟨hg,ht₂⟩ := mem_filter.mp hg
    obtain ⟨hf₁,hf₂⟩ := h f hf
    exact side_still hp hb hl hf₁.long (h g hg).1.long hf₁.ok hf₂ (ht₁.close ht₂) hne
  have hc : A.1.card ≤ 4*radius B T+1 := by
    apply fan_count hp h₁.ok h₁.long.snd hx
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨hf,ht'⟩ := mem_filter.mp hf
    apply ratio_small hb (ht'.span hb h₁.long (h f hf).1.long).1
    rw [← h₁.long.same μ]
    exact ht'.vertical hb hP (hs f hf) (h f hf).1.long.fst rfl
  have hd : A.2.card ≤ 4*radius B T+1 := by
    apply fan_count hp h₁.ok h₁.long.fst hy
    intro y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    obtain ⟨hf,ht'⟩ := mem_filter.mp hf
    have hf' := (h f hf).1.long
    exact ratio_small hb (ht'.span hb h₁.long hf').2
      (ht'.vertical hb hP (hs f hf) hf'.snd (hf'.same μ).symm)
  change A.1.card+A.2.card ≤ cost B*T
  unfold cost radius at *
  linarith only [hc,hd,ht]

theorem tile_cover (hp : Wiring.Regular P) (hb : 0 < B) (hP : Bounded P B)
    (hl : j ≤ i+L) (ht : 0 < T) (h : ∀ f ∈ E, Ready P B L T k μ f ∧ During P i j f) :
    OneScreen P i j (cost B*k) E := by
  obtain ⟨A,ha,hc,hh⟩ := select_disjoint (F := E) (V := box P B T μ) (U := P)
    (fun _ _ => filter_subset ..) (fun _ he => (h _ he).1.crowded)
  let F := screenPair E P B T μ
  refine ⟨A.image F,?_,?_,?_⟩
  · unfold guardCost
    apply (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
    apply (sum_le_sum fun e (he : e ∈ A) => (tile hp hb hP hl ht h (ha he)).2.2.2).trans
    rw [sum_const,smul_eq_mul]
    linarith only [Nat.mul_le_mul_left (cost B) hc]
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨p,q,r,_⟩ := tile hp hb hP hl ht h (ha he)
    exact ⟨p,q,Or.inl r⟩
  intro f hf
  obtain ⟨e,he,ht'⟩ := hh f hf
  have hm : f ∈ neighbours E P B T μ e := mem_filter.mpr ⟨hf,ht'⟩
  exact ⟨F e,mem_image_of_mem F he,mem_image_of_mem _ hm,mem_image_of_mem _ hm⟩

end Directions.BandGap.Escape28.Clock
