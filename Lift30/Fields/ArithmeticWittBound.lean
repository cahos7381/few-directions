/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittAxis

/-!
# There are at most five non-diametral lines when a contact is tangent
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

open scoped ComplexConjugate

theorem pencil_bound (ρ : Integers →+* κ) (hm : Odd m) (hh : 0<2*m) (ho : ‖p‖≠1)
    (ha : ¬exceptional (2*m) p) (ht : (1:ℂ)∈hits (2*m) p) (hu : partner p 1=1) :
    ((hits (2*m) p).erase 1).card ≤ 8 := by
  let U := (hits (2*m) p).erase 1
  by_contra! hn
  have hu' := hit_chord hh ho ht
  rw [hu] at hu'
  have hc : U⊆hits (2*m) p := erase_subset ..
  have hr : U⊆Directions.roots (2*m) := fun _ hx => (mem_hits.mp (hc hx)).1
  have hi (x) (hx : x∈U) : partner p x∈U ∧ partner p (partner p x)=x := by
    obtain ⟨hy,he⟩ := Fu.swap_hit hh ho (hc hx)
    exact ⟨mem_erase.mpr ⟨fun h => (mem_erase.mp hx).1
      (he.symm.trans ((congrArg (partner p) h).trans hu)),hy⟩,he⟩
  have hd (x) (hx : x∈U) : partner p x≠x :=
    fun h => ha (Or.inr ⟨x,hc hx,1,ht,(mem_erase.mp hx).1,h,hu⟩)
  let v := angle ρ hh
  have hv (x) (hx : x∈U) : 1-residue ρ hh x≠0 ∧ v x≠0 ∧ v x≠1 ∧ Red ρ (axis x) (v x) :=
    angle_clear hm hh (hr hx) (mem_erase.mp hx).1
      (fun e => ha (Or.inl ⟨_,ht,e ▸ hc hx⟩))
  have hv' : Set.InjOn v (U:Set ℂ) := by
    intro x hx y hy he
    exact (separation hm hh (hr hx) (hr hy) (angle_inj hh he)).resolve_right
      (fun e => ha (Or.inl ⟨_,hc hy,e ▸ hc hx⟩))
  let D := conj p/(conj p-1)
  have hf (x) (hx : x∈U) : axis x+axis (partner p x)=D :=
    scalar hu' ho (hit_chord hh ho (hc hx)) (mem_erase.mp hx).1 (mem_erase.mp (hi x hx).1).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by unfold U;omega)
  let t := v x+v (partner p x)
  have hs (y) (hy : y∈U) : v y+v (partner p y)=t := by
    apply Red.eq (((hv _ hy).2.2.2).add ((hv _ (hi y hy).1).2.2.2))
      (((hv _ hx).2.2.2).add ((hv _ (hi x hx).1).2.2.2))
    exact (hf _ hy).trans (hf _ hx).symm
  have ht₀ : t≠0 := by
    intro he
    have h : v (partner p x)=v x := by unfold t at he;grind
    exact hd _ hx (hv' (hi _ hx).1 hx h)
  have ht₁ : t+1≠0 := by
    intro he
    have he' : t=1 := by grind
    have hprod (z) (hz : z∈U) : z*partner p z= -1 := by
      refine (force_product hm hh (hr hz) (hr (hi _ hz).1)
        (hv _ hz).1 (hv _ (hi _ hz).1).1 ((hs _ hz).trans he')).resolve_left ?_
      intro e
      exact different hu' (hit_chord hh ho (hc hz)) (mem_erase.mp hz).1 (mem_erase.mp hz).1
        ((one_mul _).trans e.symm)
    obtain ⟨y,hy,hne⟩ := not_subset.mp (show ¬U⊆{x,partner p x} by
      intro h
      have := (card_le_card h).trans card_le_two
      unfold U at this
      omega)
    rw [mem_insert,mem_singleton,not_or] at hne
    exact different (hit_chord hh ho (hc hx)) (hit_chord hh ho (hc hy)) hne.1 hne.2
      ((hprod _ hx).trans (hprod _ hy).symm)
  obtain ⟨σ,hσ⟩ := Fu.power_galois hh (Fu.twice_coprime hm)
  apply hn.not_ge
  let o : Pencil ρ σ p m := {
    U := U
    D := D
    s := t
    a := axis
    v := v
    order := by omega
    roots := hr
    involution := hi
    fixed := hd
    scalar := hf
    reduced := fun _ hx => (hv _ hx).2.2.2
    sum := hs
    inj := hv'
    nonzero := fun _ hx => (hv _ hx).2.1
    avoid := fun _ hx => (hv _ hx).2.2.1
    s_ne := ht₀
    s_one := ht₁
    pos := fun x hx he => square_axis (mem_erase.mp hx).1
      (by rw [hσ _ (hr hx),pow_add,he,one_mul])
    neg := fun x hx he => minus_axis (mem_erase.mp hx).1
      (by rw [hσ _ (hr hx),pow_add,he,neg_one_mul]) }
  exact o.bound

theorem tangent_one (hm : Odd m) (hh : 0<2*m) (hp : p≠0) (ho : ‖p‖≠1)
    (ht : (1:ℂ)∈hits (2*m) p) (hu : partner p 1=1) :
    Fu.weight p (hits (2*m) p) ≤ 10 := by
  by_cases ha : exceptional (2*m) p
  · exact (exceptional_bound hh hp ho ha).trans (by decide)
  have h := choose_residue _ (fun ρ => pencil_bound ρ hm hh ho ha ht hu)
  have he := card_erase_add_one ht
  have hg : ((hits (2*m) p).filter fun x => partner p x=x)⊆{1} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_singleton.mpr (by_contra fun hn => ha (Or.inr ⟨x,hx,1,ht,hn,hx',hu⟩))
  have := card_le_card hg
  rw [card_singleton] at this
  unfold Fu.weight
  omega

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
