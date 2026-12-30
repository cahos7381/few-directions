/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticSoloCaps
public import Lift30.Torsion.FuSufficient

/-!
# Attaining the one-pole envelope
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

def Attains (h s d : ℕ) (double : Bool) : Prop :=
  ∃ A p, Shape h A p double ∧ (Directions.roots h \ A).card=d ∧
    (codes (cloud A p double)).card+s=2*(cloud A p double).card

theorem select_half {U : Finset ℂ} (hi : ∀ x ∈ U, partner p x ∈ U ∧ partner p (partner p x) = x) :
    ∃ B⊆U, safe B p ∧ 2*B.card=Fu.weight p U := by
  let w : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re,z.im)
  have hwinj : Function.Injective w := by
    intro z t h
    have he : (z.re,z.im) = (t.re,t.im) := congrArg ofLex h
    exact Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  let L := U.filter fun x => w x ≤ w (partner p x)
  let R := U.filter fun x => w (partner p x) ≤ w x
  have hu : L ∪ R = U := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    have := le_total (w x) (w (partner p x))
    tauto
  have hv : L ∩ R = U.filter fun x => partner p x = x := by
    ext x
    simp only [L,R,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1.1,hwinj (le_antisymm h.2.2 h.1.2)⟩,
      fun h => ⟨⟨h.1,by rw [h.2]⟩,⟨h.1,by rw [h.2]⟩⟩⟩
  have hc : L.card = R.card := by
    apply card_bij (fun x _ => partner p x)
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(hi x hx).1,by rwa [(hi x hx).2]⟩
    · intro x hx y hy h
      exact (hi x (mem_filter.mp hx).1).2.symm.trans
        ((congrArg (partner p) h).trans (hi y (mem_filter.mp hy).1).2)
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact ⟨_,mem_filter.mpr ⟨(hi x hx).1,by rwa [(hi x hx).2]⟩,(hi x hx).2⟩
  have h := card_union_add_card_inter L R
  rw [hu,hv,hc] at h
  refine ⟨L,filter_subset ..,?_,by unfold Fu.weight;omega⟩
  intro x hx hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have h' := (mem_filter.mp hy).2
  rw [(hi _ hx).2] at h'
  exact hwinj (le_antisymm h' hx')


theorem attain_single (hh : 2*d+2<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hw : Fu.weight p (Fu.ends h p)=2*m) (hc : (Fu.ends h p).card≤d+m) (he : d+s=2+m) :
    Attains h s d false := by
  have hh' : 0<h := by omega
  obtain ⟨B,hB,hs,hb⟩ := select_half (fun _ hx => swap_ends hh' ho hx)
  have ht : Fu.ends h p⊆Directions.roots h := filter_subset ..
  have hv := card_sdiff_add_card_eq_card ht
  rw [card_roots hh'] at hv
  have hl : h-d-m≤(Directions.roots h \ Fu.ends h p).card := by omega
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hl
  have hdis : Disjoint B U := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hU hy)).2 (hB hx))
  let A := B∪U
  have hs' : A⊆Directions.roots h := union_subset (hB.trans ht) (hU.trans sdiff_subset)
  have hi : A∩Fu.ends h p=B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      exact (mem_union.mp hx).resolve_right (fun hx => (mem_sdiff.mp (hU hx)).2 hy)
    exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx,hB hx⟩
  have hc' : A.card=B.card+U.card := card_union_of_disjoint hdis
  have hn : m≤h-d := by
    have hj := card_le_card ht
    rw [card_roots hh'] at hj
    have := tangent_bound ho (T:=Fu.ends h p) (fun _ hx => roots_unit hh' (ht hx))
    unfold Fu.weight at hw
    omega
  have ha : A.card+d=h := by omega
  have hz : (Directions.roots h\A).card=d := by
    have := card_sdiff_add_card_eq_card hs'
    rw [card_roots hh'] at this
    omega
  have o : Shape h A p false := by
    refine ⟨hh',hs',by omega,hp,ho,?_,by simp⟩
    intro x hx hy
    have h : x∈Fu.ends h p := mem_filter.mpr ⟨hs' hx,hs' hy⟩
    exact hs _ (hi ▸ mem_inter.mpr ⟨hx,h⟩ : x∈B)
      (hi ▸ mem_inter.mpr ⟨hy,(swap_ends hh' ho h).1⟩ : partner p x∈B)
  have hcnt := o.count
  have hsize := o.card
  simp only [rim,extra,Bool.false_eq_true,ite_false,false_and,hi] at hcnt hsize
  exact ⟨_,_,o,hz,by omega⟩

theorem attain_seven (hh : 20<h) (hd : 30∣h) (hs : s≤2) :
    Attains h s (9-s) false := by
  let w := Apex.edge 60
  have hw := Apex.edge_root (by decide : 0<60)
  have hp := Fu.radius_real hw 0
  have hg : Fu.Golden (Fu.radius w 0) := Fu.primary_golden hw
  have ht := Fu.fourteen_real (show 0<h by omega) hp.real (.inl ⟨hd,hg⟩)
  have hl := Fu.weighted_all (show 0<h by omega) hp.nz hp.off
  exact attain_single (m:=7) (by omega) hp.nz hp.off
    (by unfold Fu.weight at *;omega) (by omega) (by omega)

theorem Shape.maximal_single (o : Shape h A p false)
    (he : (codes (cloud A p false)).card+s=2*(cloud A p false).card)
    (hd : (Directions.roots h\A).card+s=9) :
    (Fu.ends h p).card=14 ∧
      ∃ u∈Directions.roots h, ∃ r : ℂ, p=u*r ∧ (starRingEnd ℂ) r=r ∧
        (30∣h ∧ Fu.Golden r ∨ 60∣h ∧ Fu.Secondary r) := by
  have h₁ := o.single_order he
  have h₂ := contact_charge (o.clear.general o.off o.unit) (subset_insert ..)
    (mem_insert_self ..) o.off o.unit (fun _ hx => swap_ends o.pos o.off hx)
  have h₃ := Fu.weighted_all o.pos o.nonzero o.off
  have hn : ((Fu.ends h p).filter fun x => partner p x=x).card=0 := by
    by_contra! hc
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have := tangent_total o.pos o.nonzero o.off hx ht
    omega
  have hc : (Fu.ends h p).card=14 := by unfold Fu.weight at *;omega
  exact ⟨hc,(Fu.ends_iff o.pos o.nonzero o.off).mp hc⟩

end External

end Directions.BandGap.Lift.Drop.Gram.Window
