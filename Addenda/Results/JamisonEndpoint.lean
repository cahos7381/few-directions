module

public import Addenda.Configurations.TightLimit
public import Addenda.Results.JamisonAlgebraic

/-!
# Finite models through the extra even endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Topology
open Filter Parcel Gauge Atlas Actual Scale Transfer
variable {ι α : Type} {G : Filter α} {S : Finset ι}
  {x y : ι → ℂ} {w g : α → ι → ℂ} {n : ℕ}

theorem jamison_one_pair (h : Parcel.Clean S x y) {i j : ι} {z : ι → ℂ} {E : Finset ℂ}
    (hi : i∈S) (hj : j∈S) (hne : i≠j) (hn : 5≤S.card) (he : Parcel.covers S x y z E)
    (hf : ∀ k∈S, k≠i → k≠j → Tight.isolated S z k) : S.card ≤ E.card :=
  Tight.one_pair h hi hj hne hn he hf

theorem jamison_endpoint_limit [Countable α] (hc : spans S x y) (hn : 7≤S.card)
    (hx : follows S w x G) (hy : follows S g y G)
    (hp : ∀ᶠ a in G, Proper S (w a) (g a))
    (hm : ∃ᶠ a in G, 2*(rays S (w a) (g a)).card+2 ≤ 3*S.card) : separate S x y := by
  apply Tight.full_limit hc hx hy hp
  rw [Tight.width,ite_eq_left hn]
  exact hm.mono fun _ h => Nat.lt_succ_of_le h

theorem jamison_endpoint_complex (ι : Type) [Fintype ι] (hn : 7≤Fintype.card ι) :
    ∃ U : Finset (ListPair ι),
      (∀ p∈U, sample p.1 p.2 ∧ ∀ k, IsAlgebraic ℚ (p.1 k) ∧ IsAlgebraic ℚ (p.2 k)) ∧
      ∀ x y : ι → ℂ, Proper univ x y → spans univ x y →
        2*(rays univ x y).card+2 ≤ 3*Fintype.card ι → ∃ p∈U, data x y p.1 p.2 := by
  refine ⟨(all_finite ι).toFinset,?_,?_⟩
  · intro p hp
    have h := (all_finite ι).mem_toFinset.mp hp
    refine ⟨?_,all_algebraic h⟩
    simp only [allModels,Set.mem_iUnion] at h
    obtain ⟨_,_,_,h,_⟩ := h
    exact h
  intro x y hp hs hm
  obtain ⟨p,h,hp⟩ := covers_samples (x:=x) (y:=y) ⟨hp,hs,by rw [short,card_univ,Tight.width,ite_eq_left hn];omega⟩
  exact ⟨p,(all_finite ι).mem_toFinset.mpr h,hp⟩


theorem jamison_endpoint_real (hn : 7≤n) :
    {C : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card=n ∧ General P ∧
      2*(lines P).card+2≤3*n ∧ affineClass P=C}.Finite := by
  apply (forms_finite (n:=n) (by omega)).subset
  rintro C ⟨P,rfl,hg,hm,rfl⟩
  exact ⟨P,rfl,⟨hg,by rw [Tight.width,ite_eq_left hn];omega⟩,rfl⟩

theorem jamison_endpoint_field (n : ℕ) (hn : 7≤n) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
      ∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+2≤3*n →
      (∀ a∈P, ∀ b∈P, ∀ c∈P, turn a b c≠0 → ∀ z∈P,
        turn a z c / turn a b c ∈ K ∧ turn a b z / turn a b c ∈ K) ∧
      (2<n → ∀ a∈P, ∀ b∈P, a≠b → ∀ u∈P, ∀ v∈P, ∀ t : ℝ, u-v=t • (b-a) → t∈K) := by
  refine ⟨Actual.field n,finite_extension n,?_⟩
  intro P hc hg hm
  subst n
  have hp : policy P := ⟨hg,by rw [Tight.width,ite_eq_left hn];omega⟩
  exact ⟨fun _ ha _ hb _ hc h _ hz => hp.local_coords ha hb hc h hz,
    fun hn _ ha _ hb he _ hu _ hv _ ht => hp.scalar hn ha hb he hu hv ht⟩

end Directions
