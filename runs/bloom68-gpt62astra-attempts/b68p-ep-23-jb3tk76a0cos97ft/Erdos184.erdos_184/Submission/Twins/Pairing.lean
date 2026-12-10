import Submission.Twins.Unmatched
import Submission.Twins.Cycle
import Submission.Twins.Bill

/-! Maximal pairing. Remove a pair and recurse on a strictly smaller
family; when unwinding the recursion route this pair avoiding the entire
previous packing. The terminal family, not every color separately at each
step, is paid with one common allowance of `n` singletons. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Twins
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma outE_zone (G : SimpleGraph V) (D S W : Finset V) : Disjoint (OutE G D S) (Zone G S W) := by
  classical
  exact disjoint_left.mpr fun _ he hz => (mem_filter.mp he).2.2 (mem_filter.mp hz).2.1

variable {A : Finset V} {m : ℕ} {T : Classes G A m} (J : Layout T)

open Classical in
lemma pack_bodies (hm : 1024 ≤ m) (hn : m^1000000 ≤ Fintype.card V) (F₀ : ES V)
    (h₀ : ∀ x ∈ T.D \ J.S, load F₀ x ≤ 256) (P : Finset (PathPiece G)) (hd : Separated P)
    (hb : ∀ p ∈ P, Body T.D J.S (m^250000) p) (hE : P.biUnion PathE ⊆ OutE G T.D J.S ∩ J.H) :
    Nonempty (Bill G J.S (P.biUnion PathE) (Zone G J.S T.W \ F₀) (P.card + Fintype.card V)) := by
  induction P using Finset.strongInductionOn with | _ P ih =>
  have hdeg (x) (hx : x ∉ J.S) : load (P.biUnion PathE) x ≤ m^333333 :=
    (Capped.load_mono (hE.trans inter_subset_right) x).trans (J.lowH x hx)
  by_cases hex : ∃ p ∈ P, ∃ q ∈ P, Mates T.col p q
  · obtain ⟨p, hp, q, hq, ht, hv⟩ := hex
    have hpq : p ≠ q := by
      rintro rfl
      exact disjoint_left.mp hv (mem_verts.mpr p.walk.start_mem_support) (mem_verts.mpr p.walk.start_mem_support)
    let R := (P.erase p).erase q
    let B := PathE p ∪ PathE q
    have hRP : R ⊆ P := (erase_subset ..).trans (erase_subset ..)
    have hstrict : R ⊂ P := Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hp)
    have hsub := biUnion_subset_biUnion_of_subset_left PathE hRP
    obtain ⟨a⟩ := ih R hstrict (hd.subset hRP) (fun t ht => hb t (hRP ht)) (hsub.trans hE)
    have hqr : q ∈ P.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
    have hsplit : insert p (insert q R) = P := by rw [show insert q R = P.erase p from insert_erase hqr, insert_erase hp]
    have hedges : R.biUnion PathE ∪ B = P.biUnion PathE := by
      rw [← hsplit, biUnion_insert, biUnion_insert]
      dsimp only [B]; ac_rfl
    have hpaid : Disjoint (R.biUnion PathE) B := by
      apply (disjoint_biUnion_left ..).mpr
      intro t ht
      obtain ⟨htq, htr⟩ := mem_erase.mp ht
      obtain ⟨htp, htP⟩ := mem_erase.mp htr
      exact disjoint_union_right.mpr ⟨hd htP hp htp, hd htP hq htq⟩
    have hB : B ⊆ P.biUnion PathE := hedges ▸ subset_union_right
    have hKB : Disjoint (Zone G J.S T.W \ F₀) B := ((outE_zone G T.D J.S T.W).mono
      (hB.trans (hE.trans inter_subset_left)) sdiff_subset).symm
    have hload (x) (hx : x ∈ T.D \ J.S) : load (F₀ ∪ a.pack.used) x ≤ 256 + 5*m^333333 := by
      have hout := (mem_sdiff.mp hx).2
      have hR := (Capped.load_mono hsub x).trans (hdeg x hout)
      exact (Capped.load_union_le ..).trans (Nat.add_le_add (h₀ x hx)
        ((a.charge x hout).trans (Nat.mul_le_mul_left 5 hR)))
    obtain ⟨C, hc, hC, hcl⟩ := close_pair J hm (hb p hp) (hb q hq) hv (congrArg Prod.fst ht)
      (congrArg Prod.snd ht) (F₀ ∪ a.pack.used) hload
    have hfree : Disjoint a.pack.used C := disjoint_left.mpr fun _ he heC =>
      (mem_sdiff.mp (hC heC)).2 (mem_union_right _ he)
    have hsubC : C ⊆ Zone G J.S T.W \ F₀ := by
      intro e he
      obtain ⟨hz, hn⟩ := mem_sdiff.mp (hC he)
      exact mem_sdiff.mpr ⟨hz, fun h => hn (mem_union_left _ h)⟩
    rw [← hedges]
    exact ⟨a.add_cycle hc hpaid hKB hfree hsubC hcl (by have := card_lt_card hstrict; omega)⟩
  · have hcount := unmatched P T.D J.S (m^250000) (m^333333) T.r T.col T.lt_col hd hb hdeg hex
    have hcost := (hcount.trans (unmatched_budget hm T.rc)).trans hn
    have he (e) (he : e ∈ P.biUnion PathE) : e ∈ G.edgeSet :=
      mem_edgeFinset.mp (mem_filter.mp (mem_inter.mp (hE he)).1).1
    refine ⟨⟨Pack.singles (P.biUnion PathE) he, (Pack.card_singles ..).trans (hcost.trans (Nat.le_add_left ..)),
      by simp, by simp, ?_⟩⟩
    intro x _; rw [Pack.used_singles]; omega

end EG.Twins
