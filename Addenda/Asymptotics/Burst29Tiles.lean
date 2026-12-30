module

public import Addenda.Asymptotics.Burst29Blocks

/-!
# Removing crowded observations with a bounded multiplicity cost

The price of one cover is independent of the rank block length and of the
vertical sampling height once the crowding threshold has been applied.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {B D H A L R T k q n M K i j : ℕ}

def price (B A : ℕ) := 2*(2*A*(16*B^2+1)+1)

theorem tile (hp : Wiring.Regular P) (hb : 0 < B) (hP : Bounded P B)
    (hl : j ≤ i+L) (ht : 0 < T) (h : ∀ f ∈ E, Marked P B A L T k μ f ∧ During P i j f)
    (hok : Safe P B T i j E) (he : e ∈ E) :
    let U := screenPair E P B T μ e
    U.1 ⊆ P ∧ U.2 ⊆ P ∧ still P U.1 i j ∧ U.1.card+U.2.card ≤ price B A*T := by
  let U := screenPair E P B T μ e
  obtain ⟨h₁,h₂⟩ := h e he
  have hx : U.1 ⊆ P := image_subset_iff.mpr fun _ hf =>
    (h _ (mem_filter.mp hf).1).1.long.fst
  have hy : U.2 ⊆ P := image_subset_iff.mpr fun _ hf =>
    (h _ (mem_filter.mp hf).1).1.long.snd
  have hs (f) (hf : f ∈ E) : |μ*(angle f-angle e)| ≤ T :=
    during h₂ (h _ hf).2 hl h₁.inside (h _ hf).1.long.direction
  refine ⟨hx,hy,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    obtain ⟨hf,ht₁⟩ := mem_filter.mp hf
    obtain ⟨hg,ht₂⟩ := mem_filter.mp hg
    exact fun h' => hok f hf g hg hne ⟨ht₁.close ht₂,h'⟩
  have hc : U.1.card ≤ 2*(A*(radius B T+1))+1 := by
    apply fan hp (radius B T) h₁.count.2 h₁.long.snd hx
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨hf,ht'⟩ := mem_filter.mp hf
    apply ratio_small hb (ht'.span hb h₁.long (h f hf).1.long).1
    rw [← h₁.long.same μ]
    exact ht'.vertical hb hP (hs f hf) (h f hf).1.long.fst rfl
  have hd : U.2.card ≤ 2*(A*(radius B T+1))+1 := by
    apply fan hp (radius B T) h₁.count.2 h₁.long.fst hy
    intro y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    obtain ⟨hf,ht'⟩ := mem_filter.mp hf
    have hf' := (h f hf).1.long
    exact ratio_small hb (ht'.span hb h₁.long hf').2
      (ht'.vertical hb hP (hs f hf) hf'.snd (hf'.same μ).symm)
  change U.1.card+U.2.card ≤ price B A*T
  unfold price radius at *
  linarith only [hc,hd,ht,Nat.mul_le_mul_left A ht]

theorem tile_cover (hp : Wiring.Regular P) (hb : 0 < B) (hP : Bounded P B)
    (hl : j ≤ i+L) (ht : 0 < T) (h : ∀ f ∈ E, Marked P B A L T k μ f ∧ During P i j f)
    (hok : Safe P B T i j E) :
    OneScreen P i j (price B A*k) E := by
  obtain ⟨U,ha,hc,hh⟩ := select_disjoint (F := E) (V := box P B T μ) (U := P)
    (fun _ _ => filter_subset ..) (fun _ he => (h _ he).1.crowded)
  let F := screenPair E P B T μ
  refine ⟨U.image F,?_,?_,?_⟩
  · unfold guardCost
    apply (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
    apply (sum_le_sum fun e (he : e ∈ U) => (tile hp hb hP hl ht h hok (ha he)).2.2.2).trans
    rw [sum_const,smul_eq_mul]
    linarith only [Nat.mul_le_mul_left (price B A) hc]
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨p,q,r,_⟩ := tile hp hb hP hl ht h hok (ha he)
    exact ⟨p,q,Or.inl r⟩
  intro f hf
  obtain ⟨e,he,ht'⟩ := hh f hf
  have hm : f ∈ neighbours E P B T μ e := mem_filter.mpr ⟨hf,ht'⟩
  exact ⟨F e,mem_image_of_mem F he,mem_image_of_mem _ hm,mem_image_of_mem _ hm⟩

theorem marked_sparse (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) {C : ℕ} (hC : 0 < C) (A k : ℕ) :
    ∃ L N, 0 < L ∧ ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (μ : ℝ) (E : Finset (ℂ × ℂ)), (∀ f ∈ E, Marked P B A L (C*L) k μ f) →
        q*E.card < P.card^2 := by
  obtain ⟨L,N,hL,h⟩ := one_sparse hd (show 0 < q*(cap A+1) by positivity) (price B A*k)
  refine ⟨L,N,hL,fun P hp hP hn hm hc μ E he => ?_⟩
  obtain ⟨F,hF,hw,hf⟩ := thin_blocks hp hb he
  apply lt_of_le_of_lt (Nat.mul_le_mul_left q hw)
  rw [← mul_assoc]
  apply h P hp hn hm hc F (fun f hx => (he f (hF hx)).long.mem)
  intro b
  apply tile_cover (L := L) (T := C*L) (μ := μ) hp hb hP
    (by rw [Nat.add_mul,one_mul]) (by positivity) _ (hf b)
  intro e he'
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he'
  exact ⟨he _ (hF h₁),(mem_filter.mp h₂).2⟩

end Directions.BandGap.Escape28.Clock.Burst
