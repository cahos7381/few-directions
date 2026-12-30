/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdRadii
/-!
# A central point forces at least twice the rim size in directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


def extras (A : Finset ℂ) := halo A \ products A

theorem extras_count (A : Finset ℂ) : (extras A).card+(products A).card=(halo A).card :=
  card_sdiff_add_card_eq_card subset_union_left

theorem extras_phase (hu : UnitSet A) (hl : ∀ x∈A, φ x=α) (hz : z∈extras A) :
    φ z=α+α := by
  have hs := mem_sdiff.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp hs.1).resolve_left hs.2)
  rw [phase_neg (by rw [norm_pow,hu _ hx,one_pow]),pow_two,phase_mul (hu _ hx) (hu _ hx),hl _ hx]

theorem extras_sub (hs : A⊆P) : extras A⊆halo P := by
  intro z hz
  have ht := mem_sdiff.mp hz
  exact mem_union_right _ (image_mono _ hs ((mem_union.mp ht.1).resolve_left ht.2))

theorem endpoint_extras (hu : UnitSet P) (hs : A⊆P) (he : ∀ x∈A, φ x=α)
    (ha : ∀ x∈P, (α≤φ x ∧ (φ x=α → x∈A)))
    (hz : z∈extras A) : z∉products P := by
  intro hp
  have hv : UnitSet A := fun _ hx => hu _ (hs hx)
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := (mem_products hu).mp hp
  have hc := extras_phase hv he hz
  rw [phase_mul (hu _ hx) (hu _ hy)] at hc
  have h₁ := ha _ hx
  have h₂ := ha _ hy
  exact (mem_sdiff.mp hz).2 (included hv (h₁.2 (by linarith [h₁.1,h₂.1]))
    (h₂.2 (by linarith [h₁.1,h₂.1])) hne)

namespace Rows
variable (o : Rows P A M B α β)
include o

theorem first_only (hx : x∈P) : α≤φ x ∧ (φ x=α → x∈A) := by
  rw [o.join] at hx
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with h|h
    · exact ⟨(o.low _ h).ge,fun _ => h⟩
    exact ⟨(o.mid _ h).1.le,fun he => ((o.mid _ h).1.ne he.symm).elim⟩
  exact ⟨o.less.le.trans (o.high _ hx).ge,fun he => (o.less.ne (he.symm.trans (o.high _ hx))).elim⟩

theorem last_only (hx : x∈P) : φ x≤β ∧ (φ x=β → x∈B) := by
  rw [o.join] at hx
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with h|h
    · exact ⟨(o.low _ h).le.trans o.less.le,fun he => (o.less.ne ((o.low _ h).symm.trans he)).elim⟩
    exact ⟨(o.mid _ h).2.le,fun he => ((o.mid _ h).2.ne he).elim⟩
  exact ⟨(o.high _ hx).le,fun _ => hx⟩

theorem disjoint_final (hz : z∈extras B) : z∉products P := by
  intro hp
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := (mem_products o.unit).mp hp
  have hc := extras_phase o.unB o.high hz
  rw [phase_mul (o.unit _ hx) (o.unit _ hy)] at hc
  have h₁ := o.last_only hx
  have h₂ := o.last_only hy
  exact (mem_sdiff.mp hz).2 (included o.unB (h₁.2 (by linarith [h₁.1,h₂.1]))
    (h₂.2 (by linarith [h₁.1,h₂.1])) hne)

theorem with_centre : products P ∪ extras A ∪ extras B⊆halo P :=
  union_subset (union_subset subset_union_left (extras_sub o.subA)) (extras_sub o.subB)

theorem combined :
    (products P ∪ extras A ∪ extras B).card=(products P).card+(extras A).card+(extras B).card := by
  rw [card_union_of_disjoint,card_union_of_disjoint]
  · exact disjoint_right.mpr (fun _ hz =>
      endpoint_extras o.unit o.subA o.low (fun _ => o.first_only) hz)
  rw [disjoint_union_left]
  refine ⟨disjoint_right.mpr fun _ hz => o.disjoint_final hz,disjoint_left.mpr ?_⟩
  intro z ha hb
  linarith [o.less,extras_phase o.unA o.low ha,extras_phase o.unB o.high hb]

theorem cost (hc : (halo P).card<2*P.card) :
    (halo A).card+(halo B).card+(A*B).card+1≤2*A.card+2*B.card := by
  have := card_le_card o.with_centre
  have := o.combined
  have := extras_count A
  have := extras_count B
  have := o.left_le
  have := o.right_le
  have := o.card
  have := card_le_card o.fan_sub
  have := o.fan_card
  omega

theorem single (t : Thin P h) (hp : AntipodeFree P) (hc : (halo P).card<2*P.card) :
    A.card=1 ∧ B.card=1 := by
  have ha : AntipodeFree A := fun _ hx hy => hp _ (o.subA hx) (o.subA hy)
  have hb : AntipodeFree B := fun _ hx hy => hp _ (o.subB hx) (o.subB hy)
  have := o.cost hc
  have := card_pos.mpr o.left
  have := card_pos.mpr o.right
  have := anti_small t hp o.subA o.left o.low
  have := anti_small t hp o.subB o.right o.high
  have := halo_lb ha
  have := halo_lb hb
  have := halo_two o.unA ha
  have := halo_two o.unB hb
  have := halo_three o.unA ha
  have := halo_three o.unB hb
  have := o.cross_le
  have := halo_equal o.unA o.unB ha
  omega

theorem paired (t : Thin P h) (hp : AntipodeFree P) (hc : (halo P).card<2*P.card) :
    Tight P A M B α β ∧ halo P=products P∪extras A∪extras B := by
  obtain ⟨h₁,h₂⟩ := o.single t hp hc
  have := card_le_card o.with_centre
  have := o.combined
  have := extras_count A
  have := extras_count B
  have := o.left_le
  have := o.right_le
  have := o.card
  have := card_le_card o.fan_sub
  have := o.fan_card
  have := o.cross_le
  have := halo_lb (P:=A) (fun _ hx hy => hp _ (o.subA hx) (o.subA hy))
  have := halo_lb (P:=B) (fun _ hx hy => hp _ (o.subB hx) (o.subB hy))
  exact ⟨⟨o,(eq_of_subset_of_card_le o.fan_sub (by omega)).symm,by omega,by omega⟩,
    (eq_of_subset_of_card_le o.with_centre (by omega)).symm⟩

end Rows

theorem no_small_centre (t : Thin P h) (hp : AntipodeFree P) (hn : 25≤P.card) :
    2*P.card≤(halo P).card := by
  by_contra! hc
  obtain ⟨A,M,B,α,β,o,hm⟩ := of_thin t hn
  obtain ⟨h₀,he⟩ := o.paired t hp hc
  obtain ⟨a,b,x,y,w⟩ := h₀.walk t hm
  have ht := w.advance w.hx w.gap
  have hz : -(x^2)∈halo P := mem_union_right _ (mem_image_of_mem _ (o.subM w.hx))
  have hφ : φ (-(x^2))=φ x+φ x := by
    rw [phase_neg (by rw [norm_pow,w.unX,one_pow]),pow_two,phase_mul w.unX w.unX]
  rw [he,h₀.exactRows,Rows.fan] at hz
  simp only [mem_union] at hz
  have hl := o.mid _ w.hx
  have hi := w.gap
  have hs := w.sum
  rcases hz with (((((h|h)|h)|h)|h)|h)|h
  · linarith [o.first h]
  · rw [translate w.ha (unit_ne w.unL) h₀.fixedA] at h
    obtain ⟨z,hz,h⟩ := mem_image.mp h
    have hz' : z= -(x/(a/x)) := by
      apply mul_left_cancel₀ (unit_ne w.unL)
      rw [h,div_div_eq_mul_div,mul_neg,mul_div_cancel₀ _ (unit_ne w.unL),pow_two]
    exact hp _ (o.subM ht) (hz' ▸ o.subM hz)
  · linarith [o.third h]
  · linarith [(o.fourth h).1]
  · linarith [o.fifth h]
  · linarith [extras_phase o.unA o.low h]
  linarith [extras_phase o.unB o.high h]

end Directions.BandGap.Lift.Drop.Gram.Three
