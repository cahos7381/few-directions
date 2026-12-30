module

public import Addenda.Limits.LoomSubdivide

/-!
Almost all ordered edges extend to a triangle within a small fixed block
and a complete multipartite group of observers in a larger block.
No weak convergence or metric normalization is used.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P T U V : Finset ℂ} {D n L q b k a i j K M r t s C : ℕ}
    {x y z u v : ℂ} {A B : ℕ → ℂ → Finset ℂ} {e : ℂ × ℂ}

def joint (P : Finset ℂ) (K b : ℕ) (x y z : ℂ) :=
  star P K b x ∩ (star P K b y ∩ star P K b z)

def Braced (P : Finset ℂ) (L K s k : ℕ) (x y : ℂ) :=
  ∃ z ∈ star P L (groupOf P L (x,y)) x, z ∈ star P L (groupOf P L (x,y)) y ∧
    Parts P K (groupOf P K (x,y)) (joint P K (groupOf P K (x,y)) x y z) s k

def bare (P : Finset ℂ) (L K s k b : ℕ) (x : ℂ) :=
  (star P K b x).filter fun y => ¬Braced P L K s k x y

def unbraced (P : Finset ℂ) (L K s k : ℕ) :=
  (P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ ¬Braced P L K s k e.1 e.2

theorem bare_flags (P : Finset ℂ) (L K s k : ℕ) :
    flags P K (bare P L K s k)=unbraced P L K s k := by
  ext e
  simp only [flags,bare,unbraced,star,mem_filter,mem_product,Prod.mk.eta]
  tauto

theorem star_of_meeting (hy : y ∈ P)
    (h : meeting P (b*K) ((b+1)*K) x y) : y ∈ star P K b x := by
  exact mem_filter.mpr ⟨hy,ne_of_apply_ne _ h.1.ne,Nat.div_eq_of_lt_le h.2.1 h.2.2⟩

theorem brace_first {F : ℕ → Finset ℂ}
    (h₁ : ∀ i < k+1, F i ⊆ bare P L K s k b x ∧ K ≤ s*(F i).card)
    (h₂ : ∀ i j, i < j → j < k+1 → ∀ u ∈ F i, ∀ v ∈ F j,
      meeting P (b*K) ((b+1)*K) u v)
    (hy : y ∈ F 0) (hz : z ∈ F 0) (hy' : y ∈ star P L j x)
    (hz' : z ∈ star P L j x) (he : z ∈ star P L j y) : False := by
  obtain ⟨hy₀,h₀⟩ := mem_filter.mp ((h₁ 0 (by omega)).1 hy)
  apply h₀
  unfold Braced
  rw [(mem_filter.mp hy').2.2,(mem_filter.mp hy₀).2.2]
  refine ⟨z,hz',he,fun i => F (i+1),?_,?_⟩
  · intro i hi
    obtain ⟨h₃,h₄⟩ := h₁ (i+1) (by omega)
    refine ⟨?_,h₄⟩
    intro u hu
    have hg := (mem_filter.mp (h₃ hu)).1
    have hup := (mem_filter.mp hg).1
    exact mem_inter.mpr ⟨hg,mem_inter.mpr
      ⟨star_of_meeting hup (h₂ 0 (i+1) (by omega) (by omega) _ hy _ hu),
       star_of_meeting hup (h₂ 0 (i+1) (by omega) (by omega) _ hz _ hu)⟩⟩
  intro i j hij hj
  exact h₂ (i+1) (j+1) (by omega) (by omega)

def noBundle (P : Finset ℂ) (K s k : ℕ) (A : ℕ → ℂ → Finset ℂ) (b : ℕ) (x : ℂ) :=
  if Parts P K b (A b x) s (k+1) then ∅ else A b x

theorem no_bundle_sub (h : Substars P K A) : Substars P K (noBundle P K s k A) := by
  intro b x hx
  unfold noBundle
  split
  · exact empty_subset _
  exact h b x hx

theorem no_bundle_not (hk : 0 < K) : NoParts P K s (k+1) (noBundle P K s k A) := by
  intro b x hx
  unfold noBundle
  split
  · rintro ⟨F,hF,_⟩
    obtain ⟨h₁,h₂⟩ := hF 0 (by omega)
    rw [subset_empty.mp h₁,card_empty,mul_zero] at h₂
    omega
  assumption

theorem bare_sub (P : Finset ℂ) (L K s k : ℕ) : Substars P K (bare P L K s k) :=
  fun _ _ _ => filter_subset ..

theorem bare_payment (hp : Regular P) (hk : 0 < K) (hx : x ∈ P)
    (b L s k : ℕ) :
    ∃ U ⊆ star P K b x,
      (bare P L K s k b x).card ≤
        (noBundle P K s k (bare P L K s k) b x).card + s*U.card ∧
      ∀ j, (localEdges P L j (star P L j x ∩ U)).card = 0 := by
  unfold noBundle
  split
  · rename_i h
    obtain ⟨F,h₁,h₂⟩ := h
    have hu := (h₁ 0 (by omega)).1.trans (bare_sub P L K s k b x hx)
    have hn := (card_le_card (bare_sub P L K s k b x hx)).trans (star_card hp hk hx)
    refine ⟨F 0,hu,(hn.trans (h₁ 0 (by omega)).2).trans (Nat.le_add_left ..),?_⟩
    intro j
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,hg,hu,hv⟩ := mem_filter.mp he
    obtain ⟨hy,hy'⟩ := mem_inter.mp hu
    obtain ⟨hz,hz'⟩ := mem_inter.mp hv
    have ht := (mem_filter.mp he).2
    exact brace_first h₁ h₂ hy' hz' hy hz (mem_filter.mpr
      ⟨(mem_filter.mp hz).1,ne_of_apply_ne _ ht.ne,hg⟩)
  exact ⟨∅,empty_subset _,by simp,fun j => by simp [localEdges]⟩

theorem paid_stars (hp : Regular P) (hk : 0 < L*M) (s k a : ℕ) :
    ∃ A, Substars P (L*M) A ∧ Isolated P L (subdivide P L M A) ∧
      selections P a (bare P L (L*M) s k) ≤
        selections P a (noBundle P (L*M) s k (bare P L (L*M) s k)) + s*selections P a A := by
  have hf (b) (x) (hx : x ∈ P) := bare_payment hp hk hx b L s k
  choose! A hA h₁ h₂ using hf
  refine ⟨A,hA,fun j x hx => h₂ (j/M) x hx j,?_⟩
  have hu (b : ℕ) (_ : b ∈ range a) :
      (∑ x ∈ P, (bare P L (L*M) s k b x).card) ≤
        (∑ x ∈ P, (noBundle P (L*M) s k (bare P L (L*M) s k) b x).card) +
        s*(∑ x ∈ P, (A b x).card) := by
    have := sum_le_sum (h₁ b)
    rwa [sum_add_distrib,←mul_sum] at this
  have hv := sum_le_sum hu
  rw [sum_add_distrib,←mul_sum] at hv
  exact hv

theorem braced_pairs (hd : 2 ≤ D) (hq : 0 < q) (k : ℕ) :
    ∃ L G N s : ℕ, 0 < L ∧ 0 < G ∧ 0 < s ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*G*M ≤ P.card →
        q*(unbraced P L (L*G*M) s k).card < P.card^2 := by
  obtain ⟨G,N₀,s,hg,hs,h₁⟩ := rich_substars hd (show 0 < 2*q by omega) k
  obtain ⟨L,N,hl,h₂⟩ := isolated_bound hd (show 0 < 2*q*s by positivity)
  refine ⟨L,G,N₀+N,s,hl,hg,hs,?_⟩
  intro P hp hn hm he M hM hsize
  let K := L*G*M
  have hk : 0 < K := by unfold K;positivity
  let a := periods P.card D K
  have ha := (period_range hk hsize D).1
  have h₃ := h₁ P hp (by omega) hm he (L*M) (by positivity)
  rw [←Nat.mul_assoc,Nat.mul_comm G L] at h₃
  have h₄ := h₂ P hp (by omega) hm he (G*M) (by positivity)
  have hsize' : L*(G*M) ≤ P.card := by rw [←Nat.mul_assoc];exact hsize
  let B := bare P L K s k
  have hB := bare_sub P L K s k
  have h₅ : 2*q*selections P a (noBundle P K s k B)<P.card^2 :=
    lt_of_not_ge (fun h => h₃ hsize _ (no_bundle_sub hB) h (no_bundle_not hk))
  obtain ⟨A,hA,hA',h₆⟩ := paid_stars hp (Nat.mul_pos hl (Nat.mul_pos hg hM)) s k a
  have h₇ := h₄ hsize' _ hA hA'
  rw [←Nat.mul_assoc] at h₆ h₇
  rw [←bare_flags,flags_count hp hk (hm.trans ha) hB]
  change selections P a B ≤ selections P a (noBundle P K s k B) + s*selections P a A at h₆
  change 2*q*s*selections P a A < P.card^2 at h₇
  change q*selections P a B < P.card^2
  linarith only [h₅,h₇,Nat.mul_le_mul_left (2*q) h₆]


end Directions.Wiring.Sectors
