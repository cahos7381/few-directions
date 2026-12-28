module

public import Directions.Conic.WirePack

/-!
# Charging repeated edges to the exceptional positions of fixed projections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}
variable {v₀ v₁ : Slot P r} {D Z : Finset (Slot P r)} {L : ℕ}

def rivals (U : Finset (Path P r)) (v : Slot P r) :=
  (sites U).filter fun w => link w=link v ∧ support w≠support v ∧ w.1.c≤v.1.c

def cloudy (v : Slot P r) (t : ℕ) :=
  ∃ rev, ¬Clear (beam P (t+8) rev ∘ win v.1.Q v.2)

theorem cloud_bound (a : Path P r) (t : ℕ) :
    ((range r).filter fun i => cloudy (a,i) t).card≤42 := by
  let H (rev : Bool) :=
    (range r).filter fun i => ¬Clear (beam P (t+8) rev ∘ win a.Q i)
  have hh (rev) : (H rev).card≤21 := by
    obtain ⟨α,β,he⟩ := beam_proj P (t+8) rev
    unfold H
    rw [he]
    exact a.clean _ _
  have hs : ((range r).filter fun i => cloudy (a,i) t) ⊆ H false∪H true := by
    intro i hi
    obtain ⟨hi,rev,h⟩ := mem_filter.mp hi
    cases rev
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add (hh _) (hh _)))

theorem cloudy_if_rival (hP : Regular P) (hv : v₀∈sites U) (hw : v₁∈rivals U v₀) :
    cloudy v₀ (stamp v₁) := by
  obtain ⟨hw,he,hn,hc⟩ := mem_filter.mp hw
  have hi := (slot_iff.mp hv).2
  have hj := (slot_iff.mp hw).2
  obtain ⟨rev,hs⟩ := v₁.1.strip hP hj
  refine ⟨rev,fun ha => hn ?_⟩
  obtain ⟨α,β,hb⟩ := beam_proj P (stamp v₁+8) rev
  rw [hb] at ha
  unfold stamp at hb
  rw [hb] at hs
  exact (v₀.1.identify v₁.1 hP hi hj he.symm hc hs ha).symm

theorem rival_count (hP : Regular P) (H : Pack U T) (hv : v₀∈sites U) :
    (rivals U v₀).card≤((range (slopeSet P).card).filter (cloudy v₀)).card := by
  apply card_le_card_of_injOn stamp
  · exact fun w hw => mem_filter.mpr ⟨mem_range.mpr (contact hP (mem_filter.mp hw).1).bound,
      cloudy_if_rival hP hv hw⟩
  intro v hv' w hw' ht
  obtain ⟨hv,he,-⟩ := mem_filter.mp hv'
  obtain ⟨hw,hf,-⟩ := mem_filter.mp hw'
  exact H.same_time hP hv hw ht (congrArg Prod.fst (he.trans hf.symm))

theorem rival_total (hP : Regular P) (H : Pack U T) :
    (∑ v∈sites U,(rivals U v).card) ≤ 42*(slopeSet P).card*U.card := by
  apply (sum_le_sum fun v hv => rival_count hP H hv).trans
  simp only [card_filter]
  rw [sum_comm]
  have hh (t) (_ : t∈range (slopeSet P).card) :
      (∑ v∈sites U, if cloudy v t then 1 else 0) ≤ U.card*42 := by
    rw [sites,sum_product]
    simpa only [card_filter,sum_const,smul_eq_mul] using
      sum_le_sum (s:=U) (fun a _ => cloud_bound a t)
  simpa only [sum_const,card_range,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using sum_le_sum hh

theorem multiplicity (hP : Regular P) (H : Pack U T) (hs : D⊆sites U)
    (hc : ∀ v∈D, (rivals U v).card≤L) (e : ℂ × ℂ) :
    (D.filter fun v => link v=e).card≤L+T := by
  let F := D.filter fun v => link v=e
  rcases F.eq_empty_or_nonempty with hf|hf
  · change F.card≤_
    simp [hf]
  obtain ⟨v,hv,hm⟩ := F.exists_max_image (fun w => w.1.c) hf
  let A := F.filter fun w => support w=support v
  have hv' : v∈sites U := hs (mem_filter.mp hv).1
  have ha : A.card ≤ T := by
    apply le_trans _ (H.small _ (slot_iff.mp hv').1)
    apply card_le_card_of_injOn center
    · intro w hw
      have he : support w=support v := (mem_filter.mp hw).2
      change center w∈support v
      rw [←he]
      exact w.1.root
    intro x hx y hy hp
    obtain ⟨hx,he⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,hf⟩ := mem_filter.mp (mem_filter.mp hy).1
    exact H.same_key hP (hs hx) (hs hy) hp (congrArg Prod.fst (he.trans hf.symm))
  have he : F ⊆ rivals U v ∪ A := by
    intro w hw
    by_cases hh : support w=support v
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hh⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hs (mem_filter.mp hw).1,
      (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm,hh,hm _ hw⟩)
  exact (card_le_card he).trans ((card_union_le ..).trans
    (Nat.add_le_add (hc _ (mem_filter.mp hv).1) ha))

end Wiring

end Directions
