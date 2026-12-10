import Submission.Upper.FourBasic

/-! The obstruction to the one-ray filter. Sample a padded square of
ordinary stars (different rows may overlap), then take one dense trace on
its leaves. Trim the rows and reserve just the names of the smaller stars.
On the other side of the unsplit core, the last-edge board supplies both the
ordinary stars and the movable last edge of each four-link. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Hub Bounce Pool

variable {V N : Type} {G : SimpleGraph V} {b d k : ℕ}

private lemma trim_stars [Fintype N] (anchor : Fin b ↪ V) (slot : Fin b → Fin b ↪ V)
    (edge : ∀ i j, G.Adj (anchor i) (slot i j)) (T : Finset (Fin b × Fin b))
    {A : ℕ} (mass : b*b < A*T.card)
    (room : (2*A)*(Fintype.card (N × Fin d) + Fintype.card N + 1) ≤ b) :
    ∃ S : Stars G N d, ∀ i j, ∃ z ∈ T, S.name (i,some j) = slot z.1 z.2 := by
  classical
  let row (i : Fin b) := nbr univ (fun i j ↦ (i,j) ∈ T) i
  have cnt : T.card ≤ ∑ i : Fin b, (row i).card := by
    rw [← card_sigma]; apply card_le_card_of_injOn (fun p ↦ (⟨p.1,p.2⟩ : Σ _ : Fin b, Fin b))
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _,mem_nbr.mpr ⟨mem_univ _,hp⟩⟩
    · intro p _ q _ eq; exact Prod.ext (congrArg Sigma.fst eq) (congrArg (fun e : Σ _ : Fin b, Fin b ↦ e.2) eq)
  obtain ⟨P,_,np,high⟩ := popular univ univ (fun i j ↦ (i,j) ∈ T) (by simp : (univ : Finset (Fin b)).card ≤ b)
    (by simp : (univ : Finset (Fin b)).card ≤ b) (mass.trans_le (Nat.mul_le_mul_left _ cnt))
  have sz : (2*A)*Fintype.card N ≤ b := (Nat.mul_le_mul_left _ (by omega)).trans room
  obtain ⟨ix,hix⟩ := choose_in N P (Nat.lt_of_mul_lt_mul_left (sz.trans_lt np)).le
  let f := ix.trans anchor
  let K := univ.image f
  have hK : K.card ≤ Fintype.card N := card_image_le.trans_eq card_univ
  let cand (z : N × Fin d) := (row (ix z.1)).image (slot (ix z.1))
  obtain ⟨l,inc,avoid⟩ := fresh_lists K cand (by
    intro z; rw [show (cand z).card = (row (ix z.1)).card from card_image_of_injective _ (slot _).injective]
    have hn := Nat.lt_of_mul_lt_mul_left (room.trans_lt (high _ (hix z.1)))
    change Fintype.card (N × Fin d) + Fintype.card N + 1 < (row (ix z.1)).card at hn
    omega)
  let name : StarPos N d → V := fun (i,j) ↦ j.elim (f i) (fun j ↦ l (i,j))
  have apart (i : N) (p : N × Fin d) : f i ≠ l p := fun eq ↦ avoid p (eq ▸ mem_image_of_mem _ (mem_univ i))
  have inj : Function.Injective name := by
    rintro ⟨i,_|j⟩ ⟨i',_|j'⟩ eq
    · exact congrArg (·,none) (f.injective eq)
    · exact (apart i _ eq).elim
    · exact (apart i' _ eq.symm).elim
    · simpa using l.injective eq
  have read (i : N) (j : Fin d) : ∃ v, (ix i,v) ∈ T ∧ l (i,j) = slot (ix i) v := by
    obtain ⟨u,hu,e⟩ := mem_image.mp (inc (i,j)); exact ⟨u,(mem_nbr.mp hu).2,e.symm⟩
  refine ⟨⟨⟨name,inj⟩,?_⟩,?_⟩
  · intro i j; obtain ⟨v,_,hv⟩ := read i j; change G.Adj (anchor (ix i)) (l (i,j)); rw [hv]; exact edge ..
  · intro i j; obtain ⟨v,hv,eq⟩ := read i j; exact ⟨(_,v),hv,eq⟩

/-- Uniform before the packing parameter `s` is chosen. If each candidate
is rich to a fixed fraction of `D²`, at most `B` anchors see more than `B`
candidates in an H-free graph. No restriction on host order. -/
theorem obstruction {h t : ℕ} (a : Hubs h → ℕ) (C : ℕ) :
    ∃ B s₀ : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s D : ℕ},
      s₀ ≤ s → (∀ v, G.degree v ≤ D) → (Alg.cleanPower (template a 4) t).Free G →
      ∀ U X : Finset V, X.card ≤ D^2 → (∀ y ∈ U, D^2 < C*(nbr X (RichEnds G 3 s) y).card) →
      ∃ E : Finset V, E.card ≤ B ∧ ∀ z, z ∉ E → (nbr U G.Adj z).card ≤ B := by
  classical
  let N := Root a
  let d := t+1
  let b := (2*(2*C))*(Fintype.card (N × Fin d) + Fintype.card N + 1)+1
  let Q := liftSize a 4 t + 1
  let Z := Fintype.card (StarPos N d)
  let M := Z+Z+4*Q+10
  let c := (2*C)*2^(b*b)
  refine ⟨b,(c+1)*M+4*Q+5,?_⟩
  intro V _ G _ s D room deg free U X hX high
  let E := univ.filter fun z ↦ b < (nbr U G.Adj z).card
  refine ⟨E,?_,fun z hz ↦ le_of_not_gt fun he ↦ hz (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
  by_contra! big
  obtain ⟨f,hf⟩ := choose_in (Fin b) E (by simpa using big.le)
  have rows (i : Fin b) := choose_in (Fin b) (nbr U G.Adj (f i)) (by simpa using (mem_filter.mp (hf i)).2.le)
  choose l hl using rows
  let val (p : Fin b × Fin b) := l p.1 p.2
  have pos : Nonempty (Fin b) := ⟨⟨0,Nat.succ_pos _⟩⟩
  obtain ⟨T,_,Y,_,nt,ny,rich⟩ := pattern (univ : Finset (Fin b × Fin b)) X (fun p ↦ RichEnds G 3 s (val p))
    univ_nonempty hX (fun p _ ↦ high _ (mem_nbr.mp (hl p.1 p.2)).1)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at nt ny
  obtain ⟨S,hit⟩ := trim_stars (N := N) (d := d) f l (fun i j ↦ (mem_nbr.mp (hl i j)).2) T nt (Nat.le_succ _)
  have cross (i : N) (j : Fin d) (y : V) (hy : y ∈ Y) : RichEnds G 3 s (S.name (i,some j)) y := by
    obtain ⟨p,hp,eq⟩ := hit i j; rw [eq]; exact rich p hp y hy
  have nY : Y.Nonempty := by by_contra! hn; simp [hn] at ny
  obtain ⟨B⟩ := last_board (m := 2) (by decide) deg _ Y nY (cross (.inl 0) (Fin.last t)) ny.le (show (c+1)*M < s by omega)
  let K := univ.image S.name
  have fee : K.card ≤ Z := card_image_le.trans_eq card_univ
  obtain ⟨F,side,away⟩ := B.stars (N := N) (b := d) (fun _ ↦ true) K (show K.card + Z < M by dsimp [M]; omega)
  have apart (p q) : S.name p ≠ F.name q := fun eq ↦ away q (eq ▸ mem_image_of_mem _ (mem_univ p))
  apply free
  apply Frame.realize (Q := Q) _ (by decide) (Nat.lt_succ_self _)
  apply (S.splice F color apart).frame
  intro i i' hi hi' j j'
  change RichEnds G 4 Q (if color i then _ else S.name (i,some j)) (if color i' then F.name (i',some j') else _)
  rw [hi,hi']; apply pack_draw; intro T ht
  apply B.extend (b := 3) (r := 1) (L := 4*Q+1) (by dsimp [M]; omega) _ (side i' j') (apart _ _) T (by omega)
  intro z hz _ T' hT'
  exact rich_draw (cross i j z (B.ports hz)) T' (by omega)

end Erdos571.Local.Four
