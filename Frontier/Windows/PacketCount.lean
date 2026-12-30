/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketGrid
public import Frontier.Windows.DiffuseTotal
public import Frontier.Windows.DiffusePlot

/-!
# All but a negligible number of targets lie on long true lines
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable (P : Flow Ω)

/-- The initial ranks and the auxiliary particles all belong to the same
spatial window. Only the crossing of the distinguished pair has to be
in the time window. -/
def observes (ω : Ω) (L N T : ℕ) (x y : ℤ) : Prop :=
  ∃ t ∈ Tail.axis T, ∃ u ∈ Tail.axis N, ∃ z ∈ Tail.axis N, P.Clear ω L t x u y z

def observations (ω : Ω) (L N T : ℕ) (bad : ℤ → Prop) : Finset (ℤ × ℤ) :=
  (Tail.axis N ×ˢ Tail.axis N).filter fun w => bad w.2 ∧ P.observes ω L N T w.1 w.2

def classPart (ω : Ω) (Q : ℤ → ℂ) (N : ℕ) (bad : ℤ → Prop) (a : ℝ) :=
  ((Tail.axis N).filter fun i => P.speed ω i = a ∧ bad i).image Q

def LongLine (ω : Ω) (Q : ℤ → ℂ) (N B : ℕ) (i : ℤ) : Prop :=
  ∃ X ⊆ (P.peers ω i N).image Q, Q i ∈ X ∧ Collinear ℝ (X : Set ℂ) ∧ B < X.card

theorem part_cap (ω : Ω) (Q : ℤ → ℂ) (N B : ℕ) (a : ℝ) {bad : ℤ → Prop}
    (hb : ∀ i, bad i → ¬P.LongLine ω Q N B i) :
    LineBound (P.classPart ω Q N bad a) B := by
  intro X hX hc
  by_contra! hh
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hh)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hX hx)
  obtain ⟨_,hi,hn⟩ := mem_filter.mp hi
  apply hb i hn
  refine ⟨X,hX.trans (image_mono _ ?_),hx,hc,hh⟩
  intro j hj
  obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hj'.trans hi.symm⟩

variable {P} {ω : Ω} {N L T J : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}

theorem RayPlot.book (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hT : 0 < T) {x y : ℤ} (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N)
    (ho : P.observes ω L N T x y) :
    ∃ j < 3*T, LineBound.GoodColumn ((Tail.axis N).image Q) (P.partner ω N Q)
      (labels L D ((j:ℤ)-T)) (Q x) (Q y) := by
  obtain ⟨t,ht,u,hu,z,hz,hc⟩ := ho
  have ht' := mem_Icc.mp ht
  refine ⟨(t+T).toNat,by omega,?_⟩
  rw [show (((t+T).toNat:ℤ)-T) = t by omega]
  exact hp.clear_column he hc hx hu hy hz

theorem FiniteSpeeds.observe (hp : P.FiniteSpeeds ω) (he : P.Separated ω)
    (L C q : ℕ) :
    ∃ k : ℕ, ∀ᶠ T in atTop, ∀ {Q D : ℤ → ℂ} {G : Set ℂ} {B J : ℕ} {bad : ℤ → Prop},
      P.RayPlot ω J ((C+1)*T) Q D G → (B+1)^k < T →
      (∀ a, LineBound (P.classPart ω Q ((C+1)*T) bad a) B) →
      q*(P.observations ω L ((C+1)*T) T bad).card < T^2 := by
  let H := C+1
  let r := 9*q
  obtain ⟨A,hA⟩ := hp (H*(2*r*H))
  obtain ⟨k,hk⟩ := Rich.packet_partition r (2*L+1) H A
  have hH : Tendsto (fun n : ℕ => H*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold H; rw [add_mul,one_mul]; exact Nat.le_add_left ..)
      tendsto_id
  refine ⟨k,?_⟩
  filter_upwards [hH.eventually hA,eventually_gt_atTop 0] with T hZ hT Q D G B J bad hQ hB hl
  let N := H*T
  let Y := (Tail.axis N).image Q
  let Z := ((Tail.axis N).filter fun i => P.speed ω i ∉ A).image Q
  let I := P.observations ω L N T bad
  let p (w : ℤ × ℤ) := (Q w.1,Q w.2)
  have hy : Y.card ≤ H*(3*T) := by
    apply card_image_le.trans
    rw [Tail.size_axis,show H*(3*T) = 3*N by unfold N;ring]
    have hn : 0 < N := Nat.mul_pos (Nat.succ_pos _) hT
    omega
  have hz : 2*r*H*Z.card < 3*T := by
    rw [mul_assoc H] at hZ
    exact (Nat.mul_le_mul_left _ card_image_le).trans_lt
      ((Nat.lt_of_mul_lt_mul_left hZ).trans_le (by omega))
  have hr (a) (_ : a ∈ A) :
      (P.classPart ω Q N bad a).card ≤ H*(3*T) ∧ LineBound (P.classPart ω Q N bad a) B :=
    ⟨(card_le_card (image_mono Q (filter_subset ..))).trans hy,hl a⟩
  have hg (i : ℕ) (_ : i < 3*T) : (labels L D ((i:ℤ)-T)).card ≤ 2*L+1 :=
    card_image_le.trans (Tail.size_axis _).le
  have hv {w : ℤ × ℤ} (hw : w ∈ I) : w.1 ∈ Tail.axis N ∧ w.2 ∈ Tail.axis N :=
    mem_product.mp (mem_filter.mp hw).1
  have hi : Set.InjOn p ↑I := by
    intro a ha b hb hab
    exact Prod.ext (hQ.injective (hv ha).1 (hv hb).1 (congrArg Prod.fst hab))
      (hQ.injective (hv ha).2 (hv hb).2 (congrArg Prod.snd hab))
  have hh : r*I.card < (3*T)^2 := by
    refine hk (Y:=Y) (s:=P.partner ω N Q) hy hr hz (hB.trans_le (by omega)) hg hi ?_
    intro w hw
    have hw' := hv hw
    obtain ⟨_,hw,ho⟩ := mem_filter.mp hw
    refine ⟨mem_image_of_mem Q hw'.1,?_,hQ.book he hT hw'.1 hw'.2 ho⟩
    by_cases ht : P.speed ω w.2 ∈ A
    · exact Or.inr ⟨_,ht,mem_image_of_mem Q (mem_filter.mpr ⟨hw'.2,rfl,hw⟩)⟩
    exact Or.inl (mem_image_of_mem Q (mem_filter.mpr ⟨hw'.2,ht⟩))
  unfold r at hh
  rw [mul_assoc,mul_pow] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem FiniteSpeeds.long_lines (hp : P.FiniteSpeeds ω) (he : P.Separated ω)
    (L C q : ℕ) :
    ∃ k : ℕ, ∀ᶠ T in atTop, ∀ {Q D : ℤ → ℂ} {G : Set ℂ} {B J : ℕ},
      P.RayPlot ω J ((C+1)*T) Q D G → (B+1)^k < T →
      q*(P.observations ω L ((C+1)*T) T
        (fun i => ¬P.LongLine ω Q ((C+1)*T) B i)).card < T^2 := by
  obtain ⟨k,hk⟩ := hp.observe he L C q
  refine ⟨k,?_⟩
  filter_upwards [hk] with T h Q D G B J hQ hB
  exact h hQ hB (fun a => P.part_cap ω Q _ B a (fun _ h => h))

end Flow

end Directions.BandGap.Lift.Rank.Wild
