module

public import Addenda.Configurations.Bands28Maximum

/-!
# Arbitrary prescribed direction sets with known maximal period
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

theorem lift_period (hh : 0<h) (X : Finset ℂ) : Periodic (Phase.lift h X) h := by
  intro c hc z hz
  rwa [mem_lift hh,mul_pow,(mem_roots hh).mp hc,one_mul,←mem_lift hh]

theorem palette_exact (hh : 0<h) (hu : UnitSet T) (hr : RigidChoice T) :
    Exact (Palette h T) h := by
  apply exact_neg
  apply (lift_period hh T).exact hh
  rwa [projection hh hu]

theorem phase_bound (hu : UnitSet X) (hr : RigidChoice (X*X))
    (hs : (X*X).card<2*X.card) : 2*X.card=(X*X).card+1 := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have he : coords A * coords A = coords (A*A) :=
    (image_mul (Units.coeHom ℂ) (s:=A) (t:=A)).symm
  rw [he] at hr
  rw [he,card_coords,card_coords] at hs ⊢
  have ha : A.Nonempty := card_pos.mp (by omega)
  let H := (A*A).mulStabilizer
  have c : Completion A H (A*H) := ⟨ha,rfl,rfl,hs⟩
  have hh : H.card≤1 := by
    have hz : coords H⊆{1} := by
      intro z hz
      rw [mem_singleton]
      exact hr z ((full_order (ha.mul ha) z).mpr
        (by rw [←c.group.coords_eq_roots];exact hz))
    simpa only [card_coords,card_singleton] using card_le_card hz
  have := Nat.mul_le_mul_left 2 (card_le_card c.contain)
  have := c.kneser
  omega

theorem phase_equation (hh : 0<h) (ht : UnitSet T)
    (he : (S*S).image (-·)=Palette h T) :
    S.image (·^h)*S.image (·^h)=T := by
  have hf : S*S=Phase.lift h T := by
    apply (Finset.image_injective (f:=fun z : ℂ => -z) neg_injective)
    exact he
  have hmul : (S*S).image (·^h)=S.image (·^h)*S.image (·^h) :=
    image_mul (powMonoidHom h : ℂ →* ℂ) (s:=S) (t:=S)
  rw [←hmul,hf,projection hh ht]

/-- The equation in the quotient has no distinct-factor restriction. -/
structure Solution (X T : Finset ℂ) : Prop where
  unit : UnitSet X
  labels : X*X=T
  width : 2*X.card=T.card+1

/-- For an arbitrary prescribed support with its maximal period, an exact
inverse. No preliminary assumptions on the positions of the points. -/
theorem inverse (hg : General P) (hh : 0<h) (ht : UnitSet T) (hr : RigidChoice T)
    (hs : codes P=Palette h T) (hn : large P.card T.card)
    (hw : T.card*h+7≤2*P.card) :
    ∃ (F : PlaneMap) (X : Finset ℂ), Solution X T ∧ Reading P h X.card F X := by
  have hm : (lines P).card+7≤2*P.card := by rw [card_lines,hs,palette_size hh ht];exact hw
  have hl := small_bands hh hs.subset
  have he := Nat.mul_le_mul_right Sight.constant
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hl) 3)
  obtain ⟨F,hf,hf',hD⟩ := bands_frame hg hn.1 hm hh (he.trans_lt hn.2)
  let S := (P.image F).erase 0
  let X := S.image (·^h)
  have hu : UnitSet X := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [norm_pow,disc_units hf _ hz,one_pow]
  have hx : X*X=T := phase_equation hh ht (hD.symm.trans hs)
  have hsub : S⊆Phase.lift h X :=
    fun _ hx => (mem_lift hh).mpr (mem_image_of_mem _ hx)
  have hsize := card_le_card hsub
  rw [card_lift hh hu] at hsize
  have hmin : P.card-1≤S.card := by
    rw [←card_image_of_injective P F.injective];exact pred_card_le_card_erase
  have hlt : (X*X).card<2*X.card := by
    rw [hx]
    exact Nat.lt_of_mul_lt_mul_right (show T.card*h<2*X.card*h by rw [mul_assoc];omega)
  have heq := phase_bound hu (by rwa [hx]) hlt
  rw [hx] at heq
  have hs' : Packed S X h := by
    refine ⟨hu,hsub,?_⟩
    rw [card_lift hh hu]
    have ht' := congrArg (·*h) heq
    rw [mul_assoc,Nat.add_mul,one_mul] at ht'
    omega
  exact ⟨F,X,⟨hu,hx,heq⟩,hf,hf',rfl,rfl,hs',by rw [hx];exact hs⟩

end Bands
end Directions
