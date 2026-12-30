module

public import Addenda.Configurations.TightUnique

/-!
# Noncollision at the additional even endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Tight

open scoped Classical
open Gauge Parcel Atlas Spectrum
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {o p q r₁ r₂ : ι}
variable {f : ℂ → ℂ}

theorem borderline (hc : Chart S x y) (hp : Parcel.Clean S u v)
    (hm : capacity S x y (fun d => (bundle S x y u v d).card+1))
    (hr : respects S x y u v) (hn : 8≤S.card)
    (hs : 2*(dirs S u v).card+2 ≤ 3*S.card) : Set.InjOn x ↑S := by
  intro i hi j hj he
  by_contra hne
  let M (d) := (bundle S x y u v d).card+1
  have h₁ : (∑ d∈dirs S x y, M d) ≤ (dirs S u v).card + (dirs S x y).card := by
    have hu : (dirs S x y).biUnion (bundle S x y u v) ⊆ dirs S u v := by
      intro a ha
      obtain ⟨d,_,h⟩ := mem_biUnion.mp ha
      exact bundle_sub hp.sep x y v d h
    unfold M
    rw [sum_add_distrib,←card_biUnion hr.disjoint,sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add_right (card_le_card hu) _
  have h₂ := weighted hc hm
  have h₃ := hc.double hm hi hj hne he
  have hb : Border S x y M := ⟨⟨hc,hm,by unfold M at *;omega⟩,by unfold M at *;omega,hn⟩
  exact hb.impossible hp hi hj hne he

open Filter
open scoped Topology
variable {α : Type} {G : Filter α} {w g : α → ι → ℂ}
theorem extended_chart (hc : Chart S x y) (hn : 8≤S.card)
    (hx : follows S w x G) (hy : follows S g y G)
    (hp : ∀ᶠ a in G, Parcel.Clean S (w a) (g a))
    (hm : ∃ᶠ a in G, 2*(dirs S (w a) (g a)).card+2 ≤ 3*S.card) :
    Set.InjOn x ↑S := by
  have h : Approach S w x G := ⟨hx,hp.mono fun _ ha => ha.sep⟩
  obtain ⟨a,hs,h₁,h₂,h₃⟩ :=
    (hm.and_eventually (hp.and ((hx.respects hy).and (h.budget y)))).exists
  exact borderline hc h₁ (h₃ _ h₁) h₂ hn hs

theorem extended [Countable α] (hc : spans S x y) (hn : 8≤S.card)
    (hx : follows S w x G) (hy : follows S g y G)
    (hp : ∀ᶠ a in G, Proper S (w a) (g a))
    (hm : ∃ᶠ a in G, 2*(rays S (w a) (g a)).card+2 ≤ 3*S.card) :
    separate S x y := by
  obtain ⟨a,ha,hv⟩ := simultaneous S x y w g
  have h₁ : ∀ᶠ b in G, Parcel.Clean S (shear (w b) (g b) a) (g b) :=
    hp.mono fun b h => ⟨(hv b).shear_sep h.sep,(h.shear a).gen⟩
  have h₂ : ∃ᶠ b in G, 2*(dirs S (shear (w b) (g b) a) (g b)).card+2 ≤ 3*S.card := by
    refine (hm.and_eventually hp).mono ?_
    rintro b ⟨hb,h⟩
    rwa [←finite_chart ((hv b).shear_sep h.sep),h.shear_card]
  have hh := extended_chart (ha.chart hc) hn (follow_shear hx hy a) hy h₁ h₂
  intro i hi j hj he he'
  exact hh hi hj (by simp [shear,he,he'])

/-- For n ≥ 7 include the extra even endpoint. For n = 7 the bounds coincide. -/
def width (n : ℕ) : ℕ := if 7≤n then 3*n+1 else 3*n

theorem base (n : ℕ) : 3*n ≤ width n := by
  unfold width
  split <;> omega

theorem full_limit [Countable α] (hc : spans S x y)
    (hx : follows S w x G) (hy : follows S g y G)
    (hp : ∀ᶠ a in G, Proper S (w a) (g a))
    (hm : ∃ᶠ a in G, 2*(rays S (w a) (g a)).card+2 < width S.card) :
    separate S x y := by
  by_cases hn : 8≤S.card
  · apply extended hc hn hx hy hp
    exact hm.mono fun a ha => by unfold width at ha;split at ha <;> omega
  apply Atlas.limit hc hx hy hp
  exact hm.mono fun a ha => by unfold width at ha;split at ha <;> omega

end Tight

end Directions
