module

public import Directions.NearMinimum.CentralRowsPack

/-!
# First coordinates not obtained from one common vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

def printed (c : Chart X G) (b : ℂ) (w : Color) :=
  ∃ x ∈ X, c.dir w.1=c.point b*c.point x

def missing (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (c : Chart X G) (b : ℂ) :=
  (pureRows P X I T).filter (fun w => ¬printed c b w)

namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem common (hD : 0<D) (hn : 8+6*D ≤ P.card) (hr : (D-1)*P.card ≤ I.card)
    (c : Chart X G) :
    ∃ b ∈ X, (missing P X I T c b).card ≤ 8*D+4 := by
  obtain ⟨M,hm,hs,hc,b,hb,he⟩ := F₀.bunch hD hn hr c
  let R := stack M T X
  have ht : (↑M : Set ℕ).PairwiseDisjoint (fun i => base X (T i)) := by
    intro i hi j hj hn
    exact F₀.same_first (mem_filter.mp (hm hi)).1 (mem_filter.mp (hm hj)).1
      hn ((he i hi).trans (he j hj).symm)
  have hx : R.card+4*M.card=M.card*P.card := by
    change (M.biUnion fun i => base X (T i)).card+_=_
    rw [card_biUnion ht,mul_comm 4,← Nat.nsmul_eq_mul,←sum_const,←sum_add_distrib]
    conv_rhs => rw [← Nat.nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro i hi
    have := F₀.base_size (hm hi)
    have := F₀.card
    omega
  have hu : R ⊆ pureRows P X I T \ missing P X I T c b := by
    intro w hw
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨in_colors (hm hi) (F₀.sub hp) hp',fun h =>
      (mem_filter.mp h).2 ⟨p,hp,?_⟩⟩
    have hx : (T i).a ∈ X := (he i hi).symm ▸ hb
    exact (c.chord hx hp (Tri.outside hp').1).trans (by rw [he i hi])
  have hd : missing P X I T c b ⊆ pureRows P X I T := filter_subset ..
  refine ⟨b,hb,?_⟩
  have h₁ := card_le_card hu
  have h₂ := card_sdiff_add_card_eq_card hd
  omega

end Focus

end CompleteViews

end Directions
