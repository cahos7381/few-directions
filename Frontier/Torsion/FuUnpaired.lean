/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveNormalize

/-!
# Classification of projective graphs with at least eleven pairs and no simultaneous antipodes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

open TwelvePanel

variable {h m : ℕ} {F G : Form}

theorem lower_order (hm : 0<m) (he : Even m) (hf : F.Proper) (hg : F.Mixed)
    (hc : 11≤(dom F (2*m)).card) (ha : Alone (2*m) F) :
    ∃ G, Nonempty (Relation (2*m) F G) ∧ G.Proper ∧ G.Mixed ∧
      11≤(dom G m).card ∧ Alone m G := by
  have hh : 0<2*m := by omega
  have d := graph_sample (h:=2*m) hf hg
  obtain ⟨u,v,hu,hv,hs⟩ := descend d hm he (d.free hh ((alone_iff hf hh).mp ha)) (by omega)
  let G := F.scale u⁻¹ v⁻¹
  have q := rescale d hu hv hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(dom F (2*m)).card by omega)
  have hn {a b : ℂ} (h : b∈roots (2*m)) (h' : a*b∈roots m) : (a⁻¹)^(2*m)=1 := by
    have hu := doubled_root ((mem_roots hm).mp h')
    rw [mul_pow,(mem_roots hh).mp h,mul_one] at hu
    rw [inv_pow,hu,inv_one]
  let r := Relation.scale (F:=F) hh (hn (d.hx _ hx) (q.hx _ hx)) (hn (d.hy _ hx) (q.hy _ hx))
  refine ⟨G,⟨r⟩,q.proper,q.mixed,hc.trans ?_,?_⟩
  · apply card_le_card_of_injOn (u*·) _ q.hi
    intro i hi
    exact mem_filter.mpr ⟨q.hx _ hi,_,q.hy _ hi,q.holds i hi⟩
  intro x y hx hy
  exact (r.symm hh).alone hh ha x y (doubled_root hx) (doubled_root hy)

theorem canonical (hf : F.Proper) (hg : F.Mixed) (hh : 0<h)
    (hc : 11≤(dom F h).card) (ha : Alone h F) :
    30∣h ∧ ∃ w, IsPrimitiveRoot w 60 ∧ Nonempty (Relation h F (exampleMap w)) := by
  induction h using Nat.strong_induction_on generalizing F with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · obtain ⟨G,⟨r⟩,hf',hg',hc',ha'⟩ := lower_order (by omega) he hf hg hc ha
        obtain ⟨hd,w,hw,⟨q⟩⟩ := ih m (by omega) hf' hg' (by omega) hc' ha'
        exact ⟨dvd_mul_of_dvd_right hd _,w,hw,⟨r.trans (q.lift (dvd_mul_left _ _)) hh⟩⟩
      exact canonical_twice he hf hg hc ha
    have := (graph_sample (h:=h) hf hg).odd he
    omega

end Panel

open TwelvePanel
variable {h : ℕ} {F : Form}

/-- A large graph without simultaneous antipodes has one model up to the two
phase rotations, inversion of the output and the choice of primitive root. -/
theorem unpaired_classification (hf : F.Proper) (hg : F.Mixed) (hh : 0<h) :
    (11≤(dom F h).card ∧ ∀ x∈dom F h,¬F.Holds (-x) (-value F x)) ↔
      30∣h ∧ ¬60∣h ∧ ∃ w, IsPrimitiveRoot w 60 ∧ Nonempty (Panel.Relation h F (exampleMap w)) := by
  rw [←Panel.alone_iff hf hh]
  constructor
  · rintro ⟨hc,ha⟩
    obtain ⟨hd,w,hw,⟨r⟩⟩ := Panel.canonical hf hg hh hc ha
    exact ⟨hd,fun he => Panel.model_anti hw he ((r.symm hh).alone hh ha),w,hw,⟨r⟩⟩
  rintro ⟨hd,he,w,hw,⟨r⟩⟩
  refine ⟨by rw [r.card hh,count hw hh hd,ite_eq_right he];decide,r.alone hh ?_⟩
  intro x y hx hy hv hn
  have hh' : Even h := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣30) hd)
  exact (free hw hh hd he).1 x
    (mem_filter.mpr ⟨(mem_roots hh).mpr hx,y,(mem_roots hh).mpr hy,hv⟩)
    (mem_filter.mpr ⟨(mem_roots hh).mpr (by rw [hh'.neg_pow,hx]),-y,
      (mem_roots hh).mpr (by rw [hh'.neg_pow,hy]),hn⟩)

theorem unpaired_count (hf : F.Proper) (hg : F.Mixed) (hh : 0<h)
    (hc : 11≤(dom F h).card) (ha : ∀ x∈dom F h,¬F.Holds (-x) (-value F x)) :
    (dom F h).card=12 := by
  obtain ⟨hd,he,w,hw,⟨r⟩⟩ := (unpaired_classification hf hg hh).mp ⟨hc,ha⟩
  rw [r.card hh,count hw hh hd,ite_eq_right he]

theorem unpaired (hf : F.Proper) (hg : F.Mixed) (hh : 0<h)
    (hc : 11≤(dom F h).card) (ha : ∀ x∈dom F h,¬F.Holds (-x) (-value F x)) :
    (dom F (2*h)).card=14 := by
  obtain ⟨hd,-,w,hw,⟨r⟩⟩ := (unpaired_classification hf hg hh).mp ⟨hc,ha⟩
  have hh' : 0<2*h := by omega
  have hd' : 60∣2*h := Nat.mul_dvd_mul_left 2 hd
  rw [(r.lift (dvd_mul_left h 2)).card hh',count hw hh' (dvd_mul_of_dvd_right hd _),ite_eq_left hd']

end Fu

end Directions.BandGap.Lift
