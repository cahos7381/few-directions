/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticQuarterModel

/-!
# Exact contacts of the right-angle model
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

namespace Quarter
open scoped ComplexConjugate
variable {B₀ C₀ : Finset ℕ} {v : ℂ}

theorem power_neg (hw : IsPrimitiveRoot w 12) (k : ℕ) :
    w^((k+6)%12)= -(w^k) := by
  have he : w^(k+6)=w^((k+6)%12) := by
    conv => lhs;arg 2;rw [←Nat.mod_add_div (k+6) 12]
    rw [pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
  rw [←he,pow_add,half hw,mul_neg_one]

theorem label_data : ∀ i∈labels, i<12 ∧ mate i∈labels ∧ mate i<12 ∧ mate i≠(i+6)%12 := by
  decide

theorem label_hit (hw : IsPrimitiveRoot w 12) (hh : 0<h) (hd : 12∣h) (hk : k∈labels) :
    w^k∈hits h (pole w) := by
  obtain ⟨_,hm,hl,hn⟩ := label_data _ hk
  have hs : group w labels ⊆ Directions.roots h := group_sub hw hh hd
  rw [mem_hits,partner_eq hw hk,←power_neg hw]
  exact ⟨hs (mem_image_of_mem _ hk),hs (mem_image_of_mem _ hm),
    fun he => hn (hw.pow_inj hl (Nat.mod_lt _ (by decide)) he)⟩

theorem tangent_info (hw : IsPrimitiveRoot w 12) (hh : 0<h) (hd : 12∣h) :
    {1,w^3}⊆tangents h (pole w) ∧ 1≠w^3 := by
  have h₀ := label_hit hw hh hd (by decide : 0∈labels)
  have h₁ := partner_eq hw (by decide : 0∈labels)
  rw [pow_zero] at h₀ h₁
  exact ⟨by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨h₀,by simpa [mate] using h₁⟩
    rw [mem_singleton] at hx
    subst x
    exact mem_filter.mpr ⟨label_hit hw hh hd (by decide : 3∈labels),
      by simpa [mate] using partner_eq hw (by decide : 3∈labels)⟩,
    (hw.pow_ne_one_of_pos_of_lt (by decide) (by decide)).symm⟩

theorem tangents_lb (hw : IsPrimitiveRoot w 12) (hh : 0<h) (hd : 12∣h) :
    2≤(tangents h (pole w)).card := by
  obtain ⟨hs,hn⟩ := tangent_info hw hh hd
  have := card_le_card hs
  rwa [card_pair hn] at this

theorem hit_labels (hw : IsPrimitiveRoot w 12) (hh : 0<h) (hd : 12∣h) :
    hits h (pole w)=group w labels := by
  obtain ⟨hs,hn⟩ := tangent_info hw hh hd
  have h₀ := mem_filter.mp (hs (mem_insert_self ..))
  have h₁ := mem_filter.mp (hs (mem_insert_of_mem (mem_singleton_self _)))
  have hb := two_tangent_bound hh (nonzero hw) (off hw) h₀.1 h₁.1 hn h₀.2 h₁.2
  have hc := tangents_lb hw hh hd
  unfold tangents at hc
  unfold Fu.weight at hb
  symm
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hk => label_hit hw hh hd hk))
  change (hits h (pole w)).card ≤ (group w labels).card
  rw [group_card hw (by decide : ∀ i∈labels,i<12),show labels.card=6 by decide]
  omega

theorem diameter (hw : IsPrimitiveRoot w 12) (hu : ‖x‖=1) :
    partner (pole w) x= -x ↔ x^2=w^3 := by
  rw [Fu.diameter_iff hu (nonzero hw) (off hw)]
  change x^2=code (pole w) ↔ _
  rw [axis hw]

theorem contact_total (hw : IsPrimitiveRoot w 12) (hh : 0<h) (hd : 24∣h) :
    Fu.weight (pole w) (Fu.ends h (pole w))=10 ∧ (Fu.ends h (pole w)).card=8 := by
  have hd' : 12∣h := dvd_trans (by decide) hd
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (w^3) (by decide : 0<2)
  have hv' : v∈Directions.roots h := by
    obtain ⟨i,hi⟩ : 8∣h := dvd_trans (by decide) hd
    rw [mem_roots hh,hi,pow_mul,show 8=2*4 by decide,pow_mul,hv,←pow_mul w 3 4,
      show 3*4=12 by decide,hw.pow_eq_one,one_pow]
  have he := even_iff_two_dvd.mpr (show 2∣h from dvd_trans (by decide) hd)
  have ha {x : ℂ} (hx : x∈Directions.roots h) : -x∈Directions.roots h :=
    (mem_roots hh).mpr (by rw [he.neg_pow];exact (mem_roots hh).mp hx)
  have add {x : ℂ} (hx : x∈Directions.roots h) (ht : x^2=w^3) :
      x∈Fu.ends h (pole w) ∧ x∉hits h (pole w) := by
    have hf := (diameter hw (roots_unit hh hx)).mpr ht
    exact ⟨mem_filter.mpr ⟨hx,by rw [hf];exact ha hx⟩,fun h => (mem_hits.mp h).2.2 hf⟩
  obtain ⟨hv₁,hv₂⟩ := add hv' hv
  obtain ⟨hn₁,hn₂⟩ := add (ha hv') (by rw [neg_sq,hv])
  have hn : -v≠v := fun e => unit_ne (roots_unit hh hv') (neg_eq_self.mp e)
  have hs : hits h (pole w)⊆Fu.ends h (pole w) := fun _ hx =>
    mem_filter.mpr ⟨(mem_hits.mp hx).1,(mem_hits.mp hx).2.1⟩
  have hm := card_le_card (insert_subset hn₁ (insert_subset hv₁ hs))
  rw [card_insert_of_notMem (show -v∉insert v (hits h (pole w)) from
    fun e => (mem_insert.mp e).elim hn hn₂),card_insert_of_notMem hv₂,hit_labels hw hh hd',
    group_card hw (by decide : ∀ i∈labels,i<12),show labels.card=6 by decide] at hm
  have hu := card_le_card (filter_subset_filter (fun x => partner (pole w) x=x) hs)
  have hc := tangents_lb hw hh hd'
  have h₀ := mem_filter.mp ((tangent_info hw hh hd').1 (mem_insert_self ..))
  have hl := tangent_total hh (nonzero hw) (off hw) (hs h₀.1) h₀.2
  unfold Fu.weight at *
  unfold tangents at hc
  omega

theorem attain_five (hh : 20<h) (hd : 24∣h) (hs : 3≤s) (hs' : s≤4) :
    Attains h s (7-s) false := by
  have hw := Apex.edge_root (by decide : 0<12)
  obtain ⟨hw',hc⟩ := contact_total hw (by omega) hd
  exact attain_single (m:=5) (by omega) (nonzero hw) (off hw) hw' (by omega) (by omega)

end Quarter

end External

end Directions.BandGap.Lift.Drop.Gram.Window
