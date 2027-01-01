/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.MarkCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Marks

/-! A certificate simultaneously proves a count and a decision criterion.
Injectivity of the quartic on the specified marks is the lower bound. -/

open Moment

def separated (d : ℕ) : List Z → Bool
  | [] => true
  | x::xs => xs.all (distinguished d x) && separated d xs

theorem separated_sound {d : ℕ} {L : List Z} (h : separated d L = true) :
    L.Pairwise (fun a b => a.value d ≠ b.value d) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    rw [separated,Bool.and_eq_true,List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun b hb => distinguished_sound (h.1 b hb),ih h.2⟩

def check (q : Spec) (n : ℕ) (A : List V) (B : List Frame) : Bool :=
  covers q A B && (q.2.flatten.all scaleOK) &&
    separated q.1 ((origin::A).map (scaled q)) && (A.length+1 == n)

def signature (q : Spec) (v : V) := quartic (model q) (v.eval q.1)

def Recognizes (q : Spec) : Prop :=
  ∀ x ∈ model q, ∀ y ∈ model q,
    pointOrbit (model q) x = pointOrbit (model q) y ↔
    quartic (model q) x = quartic (model q) y

variable {q : Spec} {A : List V} {B : List Frame} {n : ℕ}

theorem check_sound (hq : q ∈ specs) (h : check q n A B = true) :
    orbitCount (model q) = n ∧ Recognizes q := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hc,hg⟩,hs⟩,hn⟩ := h
  have hp (x : V) (hx : x ∈ origin::A) : scaleOK x = true := by
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    simp only [covers,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
    exact List.all_eq_true.mp hg x (hc.1.1 x hx)
  have sep : (origin::A).Pairwise (fun a b => signature q a ≠ signature q b) := by
    apply (List.pairwise_map.mp (separated_sound hs)).imp_of_mem
    intro x y hx hy hxy he
    apply hxy
    rw [scaled_val hq hg (hp _ hx),scaled_val hq hg (hp _ hy)]
    exact congrArg (fun r : ℝ => 328050000000 * r) he
  have he := covers_sound hc
  constructor
  · have hd : ((origin::A).map (key q)).Nodup :=
      List.pairwise_map.mpr (sep.imp fun h h' => h (quartic_of_orbit hq h'))
    rw [orbitCount,he,List.toFinset_card_of_nodup hd,List.length_map,List.length_cons,hn]
  intro x hx y hy
  refine ⟨quartic_of_orbit hq,fun eq => ?_⟩
  have rep (z : ℂ) (hz : z ∈ model q) :
      ∃ v ∈ origin::A, key q v = pointOrbit (model q) z := by
    have hz' := mem_image_of_mem (pointOrbit (model q)) hz
    rw [he,List.mem_toFinset,List.mem_map] at hz'
    exact hz'
  obtain ⟨a,ha,ha'⟩ := rep _ hx
  obtain ⟨b,hb,hb'⟩ := rep _ hy
  have nd : ((origin::A).map (signature q)).Nodup := List.pairwise_map.mpr sep
  have hab := List.inj_on_of_nodup_map nd ha hb
    ((quartic_of_orbit hq ha').trans (eq.trans (quartic_of_orbit hq hb').symm))
  rw [←ha',←hb',hab]

abbrev Record := Spec × ℕ × List V × List Frame

def verify (r : Record) := check r.1 r.2.1 r.2.2.1 r.2.2.2

theorem verify_all {T : List Record} (hv : T.all verify = true) (ht : T.map Prod.fst = specs) :
    catalogue.map orbitCount = T.map (fun r => r.2.1) ∧
      ∀ q ∈ specs, Recognizes q := by
  have h (r : Record) (hr : r ∈ T) : orbitCount (model r.1) = r.2.1 ∧ Recognizes r.1 :=
    check_sound (by rw [←ht];exact List.mem_map.mpr ⟨_,hr,rfl⟩) (List.all_eq_true.mp hv r hr)
  constructor
  · rw [catalogue,←ht,List.map_map,List.map_map]
    exact List.map_congr_left (fun r hr => (h _ hr).1)
  rw [←ht]
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact (h r hr).2

end Marks

end Atlas

end Directions.Critical
