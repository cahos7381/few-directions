/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailIntegral
public import Lift30.Fields.LatticeRank

/-!
# Affine coefficients force a majority integral at every large residue characteristic
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap
variable {K ι : Type*} [Field K] [NumberField K] {g : Grid ι} {Q : ι → K × K}
  {N M k : ℕ} {w : Window} {P : ℕ → Finset ι}

def det (X Y Z : K × K) : K :=
  (Y.1-X.1)*(Z.2-X.2) - (Y.2-X.2)*(Z.1-X.1)

def Free (Q : ι → K × K) : Prop :=
  ∃ B : ℕ, ∀ S : Finset ι, B < S.card →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, det (Q x) (Q y) (Q z) ≠ 0

def Fits (g : Grid ι) (Q : ι → K × K) (k N : ℕ) (w : Window) : Prop :=
  ∀ x y z : ι, inside g k w x → inside g k w y → inside g k w z →
    det (Q x) (Q y) (Q z) ≠ 0 → ∀ u, inside g k w u →
    ∃ a b, Outside N a ∧ Outside N b ∧ spans a b (Q x) (Q y) (Q z) (Q u)

theorem Fits.mono (h : Fits g Q k N w) (hle : N ≤ M) : Fits g Q k M w := by
  intro x y z hx hy hz hd u hu
  obtain ⟨a,b,ha,hb,he⟩ := h x y z hx hy hz hd u hu
  exact ⟨a,b,outside_mono ha hle,outside_mono hb hle,he⟩

theorem Fits.saturated {B : ℕ} (h : Fits g Q k N w)
    (hf : ∀ S : Finset ι, B < S.card →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, det (Q x) (Q y) (Q z) ≠ 0) :
    Saturated g k (fun i => Exterior N (Q i)) w B := by
  intro S hS hs u hu
  obtain ⟨x,hx,y,hy,z,hz,hd⟩ := hf S hS
  obtain ⟨a,b,ha,hb,he⟩ :=
    h x y z (hs x hx).1 (hs y hy).1 (hs z hz).1 hd u hu
  exact he.exterior ha hb (hs x hx).2 (hs y hy).2 (hs z hz).2

def Rare (g : Grid ι) (Q : ι → K × K) : Prop :=
  ∀ c k q : ℕ, ∃ N : ℕ, ∀ᶠ r : ℕ in atTop,
    q*((box (c*r)).filter fun w => ¬Fits g Q k N w).card < r^2

theorem Rare.scarce (h : Rare g Q) (hfQ : Free Q) : Scarce g (fun N i => Exterior N (Q i)) := by
  obtain ⟨B,hfQ⟩ := hfQ
  refine ⟨B,?_⟩
  intro c k q
  obtain ⟨N,hN⟩ := h c k q
  refine ⟨N,?_⟩
  filter_upwards [hN] with r hr M hm
  apply lt_of_le_of_lt _ hr
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,fun he => hs ((he.mono hm).saturated hfQ)⟩

theorem Rare.majority (h : Rare g Q) (hfQ : Free Q) (hs : Sweep g P) :
    ∀ᶠ N in atTop, ∀ r : ℕ, Majority (P r) (fun i => Exterior N (Q i)) :=
  hs.majority (exhausts_exterior Q) (h.scarce hfQ)

theorem no_row {g : Grid ℤ} {Q : ℤ → K × K} {v u : ℤ → ℝ} {b : ℝ}
    {σ : K →ₐ[ℚ] ℝ} (h : Rare g Q) (hfQ : Free Q) (hs : Sweep g ranks)
    (hf : ∀ N, FiniteTight ranks Q N) (ha : ArchTight ranks Q σ)
    (hi : Function.Injective v) (hv : ∀ i, |v i| ≤ 1)
    (hu : ∀ i : ℤ, |u i| ≤ 2*|(i:ℝ)|+b)
    (hg : ∃ B : ℕ, ∀ r, LineBound ((ranks r).image (point v u)) B)
    (C : Chart) (hr : ∀ r, C.onSet σ Q (point v u) (ranks r)) : False :=
  hs.contra (exhausts_exterior Q) (h.scarce hfQ) (rank_scarcity hf ha hi hv hu hg C hr)

end Directions.BandGap.Lift.Tail
