module

public import Lift30.Background.Rigidity.Escape28LanternShift

/-!
# Many four-point witnesses with the same two displacement vectors
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

variable {P : Finset ℂ} {R : ℂ → ℂ → Prop} {D : ℕ}

structure Shape (P : Finset ℂ) (R : ℂ → ℂ → Prop) (a b x y : ℂ) : Prop where
  x_mem : x ∈ P
  y_mem : y ∈ P
  u_mem : x+a ∈ P
  z_mem : x+b ∈ P
  xu : R x (x+a)
  xz : R x (x+b)
  uz : R (x+a) (x+b)
  xy : R x y
  uy : R (x+a) y
  zy : R (x+b) y

theorem shapes (hn : 0 < P.card) (hd : (P-P).card ≤ D*P.card)
    (hw : 64*waste P R ≤ P.card^2) :
    ∃ a b : ℂ, ∃ E : Finset (ℂ × ℂ), P.card^2 ≤ 16*D^2*E.card ∧
      ∀ e ∈ E, Shape P R a b e.1 e.2 := by
  let A := core P R
  have ha : A ⊆ P := filter_subset ..
  have hA : P.card ≤ 2*A.card := by
    have hh := core_bound hn hw
    change 8*(P \ A).card ≤ P.card at hh
    have ht := card_sdiff_add_card_eq_card ha
    omega
  have hs (x u z) : common P R x u z ⊆ P := (filter_subset ..).trans ha
  obtain ⟨a,U,hu,hU,h₁⟩ := translate hn hd ha (fun x => common P R x x x)
    (fun x _ => hs ..) (fun _ hx => common_bound hn hw hx hx hx)
  have hu' (x) (h : x ∈ U) : x+a ∈ A := (mem_filter.mp (h₁ x h)).1
  obtain ⟨b,V,hv,hV,h₂⟩ := translate hn hd (hu.trans ha) (fun x => common P R x (x+a) (x+a))
    (fun x _ => hs ..) (fun x h => common_bound hn hw (hu h) (hu' x h) (hu' x h))
  have hv' (x) (h : x ∈ V) : x+b ∈ A := (mem_filter.mp (h₂ x h)).1
  let F (x : ℂ) := common P R x (x+a) (x+b)
  let E := V.biUnion fun x => (F x).image fun y => (x,y)
  have he : E.card = ∑ x ∈ V, (F x).card := by
    unfold E
    rw [card_biUnion]
    · exact sum_congr rfl fun x _ => card_image_of_injective _ (fun y z h => congrArg Prod.snd h)
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro e hx hy
    obtain ⟨u,_,he⟩ := mem_image.mp hx
    obtain ⟨v,_,he'⟩ := mem_image.mp hy
    exact hne (congrArg Prod.fst (he.trans he'.symm))
  have hE : V.card*P.card ≤ 2*E.card := by
    rw [he,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x h => common_bound hn hw (hu (hv h)) (hu' x (hv h)) (hv' x h)
  have hh : P.card ≤ 8*D^2*V.card := by
    apply hA.trans
    apply (Nat.mul_le_mul_left _ hU).trans
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hV)).trans_eq (by ring)
  refine ⟨a,b,E,?_,?_⟩
  · linarith only [Nat.mul_le_mul_right P.card hh,Nat.mul_le_mul_left (D^2) hE]
  intro e h
  obtain ⟨x,hx,hm⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
  obtain ⟨hy,hxy,huy,hzy⟩ := mem_filter.mp hy
  exact ⟨ha (hu (hv hx)),ha hy,ha (hu' _ (hv hx)),ha (hv' _ hx),
    (mem_filter.mp (h₁ x (hv hx))).2.1,(mem_filter.mp (h₂ x hx)).2.1,
    (mem_filter.mp (h₂ x hx)).2.2.1,hxy,huy,hzy⟩

end Directions.BandGap.Escape28.Shift
