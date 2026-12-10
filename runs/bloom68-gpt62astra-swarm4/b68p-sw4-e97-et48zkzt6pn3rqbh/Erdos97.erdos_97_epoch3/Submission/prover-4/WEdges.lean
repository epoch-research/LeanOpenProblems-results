import Submission.WEdgesAlg

/-! # Four certified unit-distance neighbors at every vertex

Each entry `(j,e)` in the row for `i` proposes the vertex `j` as a neighbor, using
quadratic equation `e`. The kernel checks the four coefficient identities and the
distinctness of the four indices in each row. It also checks coverage of all 168 rows.
-/

namespace E97Cert
namespace EdgeCert

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private structure Incidences where
  idx : Fin 168
  edges : Fin 4 → Fin 168 × Fin 56

private def block00 : List Incidences := [
  ⟨0, ![(57, 39), (79, 1), (88, 2), (111, 38)]⟩,
  ⟨1, ![(58, 40), (78, 3), (90, 4), (112, 39)]⟩,
  ⟨2, ![(59, 41), (83, 5), (86, 6), (113, 40)]⟩,
  ⟨3, ![(60, 42), (80, 7), (90, 8), (114, 41)]⟩]

private def block01 : List Incidences := [
  ⟨4, ![(61, 43), (84, 9), (87, 10), (115, 42)]⟩,
  ⟨5, ![(62, 44), (84, 11), (88, 12), (116, 43)]⟩,
  ⟨6, ![(63, 45), (86, 13), (87, 14), (117, 44)]⟩,
  ⟨7, ![(64, 46), (85, 15), (89, 16), (118, 45)]⟩]

private def block02 : List Incidences := [
  ⟨8, ![(65, 47), (85, 17), (90, 18), (119, 46)]⟩,
  ⟨9, ![(66, 48), (88, 19), (89, 20), (120, 47)]⟩,
  ⟨10, ![(67, 49), (83, 21), (91, 22), (121, 48)]⟩,
  ⟨11, ![(68, 50), (84, 23), (91, 24), (122, 49)]⟩]

private def block03 : List Incidences := [
  ⟨12, ![(69, 51), (85, 25), (91, 26), (123, 50)]⟩,
  ⟨13, ![(70, 52), (84, 27), (92, 28), (124, 51)]⟩,
  ⟨14, ![(71, 53), (85, 29), (92, 30), (125, 52)]⟩,
  ⟨15, ![(72, 54), (86, 31), (92, 32), (126, 53)]⟩]

private def block04 : List Incidences := [
  ⟨16, ![(73, 55), (87, 33), (92, 34), (127, 54)]⟩,
  ⟨17, ![(89, 35), (90, 36), (91, 37), (128, 55)]⟩,
  ⟨18, ![(94, 34), (95, 32), (96, 30), (97, 28)]⟩,
  ⟨19, ![(93, 37), (98, 26), (99, 24), (100, 22)]⟩]

private def block05 : List Incidences := [
  ⟨20, ![(93, 36), (102, 18), (107, 8), (109, 4)]⟩,
  ⟨21, ![(93, 35), (101, 20), (103, 16), (111, 0)]⟩,
  ⟨22, ![(101, 19), (105, 12), (110, 2), (113, 3)]⟩,
  ⟨23, ![(94, 33), (104, 14), (106, 10), (112, 1)]⟩]

private def block06 : List Incidences := [
  ⟨24, ![(95, 31), (104, 13), (108, 6), (115, 7)]⟩,
  ⟨25, ![(96, 29), (98, 25), (102, 17), (103, 15)]⟩,
  ⟨26, ![(97, 27), (99, 23), (105, 11), (106, 9)]⟩,
  ⟨27, ![(100, 21), (108, 5), (114, 5), (122, 21)]⟩]

private def block07 : List Incidences := [
  ⟨28, ![(116, 9), (117, 11), (123, 23), (125, 27)]⟩,
  ⟨29, ![(119, 15), (120, 17), (124, 25), (126, 29)]⟩,
  ⟨30, ![(107, 7), (114, 6), (118, 13), (127, 31)]⟩,
  ⟨31, ![(110, 1), (116, 10), (118, 14), (128, 33)]⟩]

private def block08 : List Incidences := [
  ⟨32, ![(109, 3), (112, 2), (117, 12), (121, 19)]⟩,
  ⟨33, ![(111, 0), (119, 16), (121, 20), (129, 35)]⟩,
  ⟨34, ![(113, 4), (115, 8), (120, 18), (129, 36)]⟩,
  ⟨35, ![(122, 22), (123, 24), (124, 26), (129, 37)]⟩]

private def block09 : List Incidences := [
  ⟨36, ![(125, 28), (126, 30), (127, 32), (128, 34)]⟩,
  ⟨37, ![(94, 55), (131, 37), (132, 36), (133, 35)]⟩,
  ⟨38, ![(95, 54), (130, 34), (135, 33), (149, 55)]⟩,
  ⟨39, ![(96, 53), (130, 32), (136, 31), (150, 54)]⟩]

private def block10 : List Incidences := [
  ⟨40, ![(97, 52), (130, 30), (137, 29), (151, 53)]⟩,
  ⟨41, ![(98, 51), (130, 28), (138, 27), (152, 52)]⟩,
  ⟨42, ![(99, 50), (131, 26), (137, 25), (153, 51)]⟩,
  ⟨43, ![(100, 49), (131, 24), (138, 23), (154, 50)]⟩]

private def block11 : List Incidences := [
  ⟨44, ![(101, 48), (131, 22), (139, 21), (155, 49)]⟩,
  ⟨45, ![(102, 47), (133, 20), (134, 19), (156, 48)]⟩,
  ⟨46, ![(103, 46), (132, 18), (137, 17), (157, 47)]⟩,
  ⟨47, ![(104, 45), (133, 16), (137, 15), (158, 46)]⟩]

private def block12 : List Incidences := [
  ⟨48, ![(105, 44), (135, 14), (136, 13), (159, 45)]⟩,
  ⟨49, ![(106, 43), (134, 12), (138, 11), (160, 44)]⟩,
  ⟨50, ![(107, 42), (135, 10), (138, 9), (161, 43)]⟩,
  ⟨51, ![(108, 41), (132, 8), (142, 7), (162, 42)]⟩]

private def block13 : List Incidences := [
  ⟨52, ![(109, 40), (136, 6), (139, 5), (163, 41)]⟩,
  ⟨53, ![(110, 39), (132, 4), (144, 3), (164, 40)]⟩,
  ⟨54, ![(111, 38), (134, 2), (143, 1), (165, 39)]⟩,
  ⟨55, ![(112, 38), (133, 0), (145, 0), (166, 38)]⟩]

private def block14 : List Incidences := [
  ⟨56, ![(113, 39), (135, 1), (144, 2), (167, 38)]⟩,
  ⟨57, ![(0, 39), (114, 40), (134, 3), (146, 4)]⟩,
  ⟨58, ![(1, 40), (115, 41), (139, 5), (142, 6)]⟩,
  ⟨59, ![(2, 41), (116, 42), (136, 7), (146, 8)]⟩]

private def block15 : List Incidences := [
  ⟨60, ![(3, 42), (117, 43), (140, 9), (143, 10)]⟩,
  ⟨61, ![(4, 43), (118, 44), (140, 11), (144, 12)]⟩,
  ⟨62, ![(5, 44), (119, 45), (142, 13), (143, 14)]⟩,
  ⟨63, ![(6, 45), (120, 46), (141, 15), (145, 16)]⟩]

private def block16 : List Incidences := [
  ⟨64, ![(7, 46), (121, 47), (141, 17), (146, 18)]⟩,
  ⟨65, ![(8, 47), (122, 48), (144, 19), (145, 20)]⟩,
  ⟨66, ![(9, 48), (123, 49), (139, 21), (147, 22)]⟩,
  ⟨67, ![(10, 49), (124, 50), (140, 23), (147, 24)]⟩]

private def block17 : List Incidences := [
  ⟨68, ![(11, 50), (125, 51), (141, 25), (147, 26)]⟩,
  ⟨69, ![(12, 51), (126, 52), (140, 27), (148, 28)]⟩,
  ⟨70, ![(13, 52), (127, 53), (141, 29), (148, 30)]⟩,
  ⟨71, ![(14, 53), (128, 54), (142, 31), (148, 32)]⟩]

private def block18 : List Incidences := [
  ⟨72, ![(15, 54), (129, 55), (143, 33), (148, 34)]⟩,
  ⟨73, ![(16, 55), (145, 35), (146, 36), (147, 37)]⟩,
  ⟨74, ![(150, 34), (151, 32), (152, 30), (153, 28)]⟩,
  ⟨75, ![(149, 37), (154, 26), (155, 24), (156, 22)]⟩]

private def block19 : List Incidences := [
  ⟨76, ![(149, 36), (158, 18), (163, 8), (165, 4)]⟩,
  ⟨77, ![(149, 35), (157, 20), (159, 16), (167, 0)]⟩,
  ⟨78, ![(1, 3), (157, 19), (161, 12), (166, 2)]⟩,
  ⟨79, ![(0, 1), (150, 33), (160, 14), (162, 10)]⟩]

private def block20 : List Incidences := [
  ⟨80, ![(3, 7), (151, 31), (160, 13), (164, 6)]⟩,
  ⟨81, ![(152, 29), (154, 25), (158, 17), (159, 15)]⟩,
  ⟨82, ![(153, 27), (155, 23), (161, 11), (162, 9)]⟩,
  ⟨83, ![(2, 5), (10, 21), (156, 21), (164, 5)]⟩]

private def block21 : List Incidences := [
  ⟨84, ![(4, 9), (5, 11), (11, 23), (13, 27)]⟩,
  ⟨85, ![(7, 15), (8, 17), (12, 25), (14, 29)]⟩,
  ⟨86, ![(2, 6), (6, 13), (15, 31), (163, 7)]⟩,
  ⟨87, ![(4, 10), (6, 14), (16, 33), (166, 1)]⟩]

private def block22 : List Incidences := [
  ⟨88, ![(0, 2), (5, 12), (9, 19), (165, 3)]⟩,
  ⟨89, ![(7, 16), (9, 20), (17, 35), (167, 0)]⟩,
  ⟨90, ![(1, 4), (3, 8), (8, 18), (17, 36)]⟩,
  ⟨91, ![(10, 22), (11, 24), (12, 26), (17, 37)]⟩]

private def block23 : List Incidences := [
  ⟨92, ![(13, 28), (14, 30), (15, 32), (16, 34)]⟩,
  ⟨93, ![(19, 37), (20, 36), (21, 35), (150, 55)]⟩,
  ⟨94, ![(18, 34), (23, 33), (37, 55), (151, 54)]⟩,
  ⟨95, ![(18, 32), (24, 31), (38, 54), (152, 53)]⟩]

private def block24 : List Incidences := [
  ⟨96, ![(18, 30), (25, 29), (39, 53), (153, 52)]⟩,
  ⟨97, ![(18, 28), (26, 27), (40, 52), (154, 51)]⟩,
  ⟨98, ![(19, 26), (25, 25), (41, 51), (155, 50)]⟩,
  ⟨99, ![(19, 24), (26, 23), (42, 50), (156, 49)]⟩]

private def block25 : List Incidences := [
  ⟨100, ![(19, 22), (27, 21), (43, 49), (157, 48)]⟩,
  ⟨101, ![(21, 20), (22, 19), (44, 48), (158, 47)]⟩,
  ⟨102, ![(20, 18), (25, 17), (45, 47), (159, 46)]⟩,
  ⟨103, ![(21, 16), (25, 15), (46, 46), (160, 45)]⟩]

private def block26 : List Incidences := [
  ⟨104, ![(23, 14), (24, 13), (47, 45), (161, 44)]⟩,
  ⟨105, ![(22, 12), (26, 11), (48, 44), (162, 43)]⟩,
  ⟨106, ![(23, 10), (26, 9), (49, 43), (163, 42)]⟩,
  ⟨107, ![(20, 8), (30, 7), (50, 42), (164, 41)]⟩]

private def block27 : List Incidences := [
  ⟨108, ![(24, 6), (27, 5), (51, 41), (165, 40)]⟩,
  ⟨109, ![(20, 4), (32, 3), (52, 40), (166, 39)]⟩,
  ⟨110, ![(22, 2), (31, 1), (53, 39), (167, 38)]⟩,
  ⟨111, ![(0, 38), (21, 0), (33, 0), (54, 38)]⟩]

private def block28 : List Incidences := [
  ⟨112, ![(1, 39), (23, 1), (32, 2), (55, 38)]⟩,
  ⟨113, ![(2, 40), (22, 3), (34, 4), (56, 39)]⟩,
  ⟨114, ![(3, 41), (27, 5), (30, 6), (57, 40)]⟩,
  ⟨115, ![(4, 42), (24, 7), (34, 8), (58, 41)]⟩]

private def block29 : List Incidences := [
  ⟨116, ![(5, 43), (28, 9), (31, 10), (59, 42)]⟩,
  ⟨117, ![(6, 44), (28, 11), (32, 12), (60, 43)]⟩,
  ⟨118, ![(7, 45), (30, 13), (31, 14), (61, 44)]⟩,
  ⟨119, ![(8, 46), (29, 15), (33, 16), (62, 45)]⟩]

private def block30 : List Incidences := [
  ⟨120, ![(9, 47), (29, 17), (34, 18), (63, 46)]⟩,
  ⟨121, ![(10, 48), (32, 19), (33, 20), (64, 47)]⟩,
  ⟨122, ![(11, 49), (27, 21), (35, 22), (65, 48)]⟩,
  ⟨123, ![(12, 50), (28, 23), (35, 24), (66, 49)]⟩]

private def block31 : List Incidences := [
  ⟨124, ![(13, 51), (29, 25), (35, 26), (67, 50)]⟩,
  ⟨125, ![(14, 52), (28, 27), (36, 28), (68, 51)]⟩,
  ⟨126, ![(15, 53), (29, 29), (36, 30), (69, 52)]⟩,
  ⟨127, ![(16, 54), (30, 31), (36, 32), (70, 53)]⟩]

private def block32 : List Incidences := [
  ⟨128, ![(17, 55), (31, 33), (36, 34), (71, 54)]⟩,
  ⟨129, ![(33, 35), (34, 36), (35, 37), (72, 55)]⟩,
  ⟨130, ![(38, 34), (39, 32), (40, 30), (41, 28)]⟩,
  ⟨131, ![(37, 37), (42, 26), (43, 24), (44, 22)]⟩]

private def block33 : List Incidences := [
  ⟨132, ![(37, 36), (46, 18), (51, 8), (53, 4)]⟩,
  ⟨133, ![(37, 35), (45, 20), (47, 16), (55, 0)]⟩,
  ⟨134, ![(45, 19), (49, 12), (54, 2), (57, 3)]⟩,
  ⟨135, ![(38, 33), (48, 14), (50, 10), (56, 1)]⟩]

private def block34 : List Incidences := [
  ⟨136, ![(39, 31), (48, 13), (52, 6), (59, 7)]⟩,
  ⟨137, ![(40, 29), (42, 25), (46, 17), (47, 15)]⟩,
  ⟨138, ![(41, 27), (43, 23), (49, 11), (50, 9)]⟩,
  ⟨139, ![(44, 21), (52, 5), (58, 5), (66, 21)]⟩]

private def block35 : List Incidences := [
  ⟨140, ![(60, 9), (61, 11), (67, 23), (69, 27)]⟩,
  ⟨141, ![(63, 15), (64, 17), (68, 25), (70, 29)]⟩,
  ⟨142, ![(51, 7), (58, 6), (62, 13), (71, 31)]⟩,
  ⟨143, ![(54, 1), (60, 10), (62, 14), (72, 33)]⟩]

private def block36 : List Incidences := [
  ⟨144, ![(53, 3), (56, 2), (61, 12), (65, 19)]⟩,
  ⟨145, ![(55, 0), (63, 16), (65, 20), (73, 35)]⟩,
  ⟨146, ![(57, 4), (59, 8), (64, 18), (73, 36)]⟩,
  ⟨147, ![(66, 22), (67, 24), (68, 26), (73, 37)]⟩]

private def block37 : List Incidences := [
  ⟨148, ![(69, 28), (70, 30), (71, 32), (72, 34)]⟩,
  ⟨149, ![(38, 55), (75, 37), (76, 36), (77, 35)]⟩,
  ⟨150, ![(39, 54), (74, 34), (79, 33), (93, 55)]⟩,
  ⟨151, ![(40, 53), (74, 32), (80, 31), (94, 54)]⟩]

private def block38 : List Incidences := [
  ⟨152, ![(41, 52), (74, 30), (81, 29), (95, 53)]⟩,
  ⟨153, ![(42, 51), (74, 28), (82, 27), (96, 52)]⟩,
  ⟨154, ![(43, 50), (75, 26), (81, 25), (97, 51)]⟩,
  ⟨155, ![(44, 49), (75, 24), (82, 23), (98, 50)]⟩]

private def block39 : List Incidences := [
  ⟨156, ![(45, 48), (75, 22), (83, 21), (99, 49)]⟩,
  ⟨157, ![(46, 47), (77, 20), (78, 19), (100, 48)]⟩,
  ⟨158, ![(47, 46), (76, 18), (81, 17), (101, 47)]⟩,
  ⟨159, ![(48, 45), (77, 16), (81, 15), (102, 46)]⟩]

private def block40 : List Incidences := [
  ⟨160, ![(49, 44), (79, 14), (80, 13), (103, 45)]⟩,
  ⟨161, ![(50, 43), (78, 12), (82, 11), (104, 44)]⟩,
  ⟨162, ![(51, 42), (79, 10), (82, 9), (105, 43)]⟩,
  ⟨163, ![(52, 41), (76, 8), (86, 7), (106, 42)]⟩]

private def block41 : List Incidences := [
  ⟨164, ![(53, 40), (80, 6), (83, 5), (107, 41)]⟩,
  ⟨165, ![(54, 39), (76, 4), (88, 3), (108, 40)]⟩,
  ⟨166, ![(55, 38), (78, 2), (87, 1), (109, 39)]⟩,
  ⟨167, ![(56, 38), (77, 0), (89, 0), (110, 38)]⟩]

private def table : List Incidences :=
  [block00, block01, block02, block03, block04, block05, block06, block07,
    block08, block09, block10, block11, block12, block13, block14, block15,
    block16, block17, block18, block19, block20, block21, block22, block23,
    block24, block25, block26, block27, block28, block29, block30, block31,
    block32, block33, block34, block35, block36, block37, block38, block39,
    block40, block41].flatten

private def rowOK (p : Incidences) : Bool :=
  decide (∀ a b : Fin 4, (p.edges a).1 = (p.edges b).1 → a = b) &&
    decide (∀ k : Fin 4, edgeOK p.idx (p.edges k).1 (p.edges k).2 = true)

private theorem ok00 : block00.all rowOK = true := by decide +kernel
private theorem ok01 : block01.all rowOK = true := by decide +kernel
private theorem ok02 : block02.all rowOK = true := by decide +kernel
private theorem ok03 : block03.all rowOK = true := by decide +kernel
private theorem ok04 : block04.all rowOK = true := by decide +kernel
private theorem ok05 : block05.all rowOK = true := by decide +kernel
private theorem ok06 : block06.all rowOK = true := by decide +kernel
private theorem ok07 : block07.all rowOK = true := by decide +kernel
private theorem ok08 : block08.all rowOK = true := by decide +kernel
private theorem ok09 : block09.all rowOK = true := by decide +kernel
private theorem ok10 : block10.all rowOK = true := by decide +kernel
private theorem ok11 : block11.all rowOK = true := by decide +kernel
private theorem ok12 : block12.all rowOK = true := by decide +kernel
private theorem ok13 : block13.all rowOK = true := by decide +kernel
private theorem ok14 : block14.all rowOK = true := by decide +kernel
private theorem ok15 : block15.all rowOK = true := by decide +kernel
private theorem ok16 : block16.all rowOK = true := by decide +kernel
private theorem ok17 : block17.all rowOK = true := by decide +kernel
private theorem ok18 : block18.all rowOK = true := by decide +kernel
private theorem ok19 : block19.all rowOK = true := by decide +kernel
private theorem ok20 : block20.all rowOK = true := by decide +kernel
private theorem ok21 : block21.all rowOK = true := by decide +kernel
private theorem ok22 : block22.all rowOK = true := by decide +kernel
private theorem ok23 : block23.all rowOK = true := by decide +kernel
private theorem ok24 : block24.all rowOK = true := by decide +kernel
private theorem ok25 : block25.all rowOK = true := by decide +kernel
private theorem ok26 : block26.all rowOK = true := by decide +kernel
private theorem ok27 : block27.all rowOK = true := by decide +kernel
private theorem ok28 : block28.all rowOK = true := by decide +kernel
private theorem ok29 : block29.all rowOK = true := by decide +kernel
private theorem ok30 : block30.all rowOK = true := by decide +kernel
private theorem ok31 : block31.all rowOK = true := by decide +kernel
private theorem ok32 : block32.all rowOK = true := by decide +kernel
private theorem ok33 : block33.all rowOK = true := by decide +kernel
private theorem ok34 : block34.all rowOK = true := by decide +kernel
private theorem ok35 : block35.all rowOK = true := by decide +kernel
private theorem ok36 : block36.all rowOK = true := by decide +kernel
private theorem ok37 : block37.all rowOK = true := by decide +kernel
private theorem ok38 : block38.all rowOK = true := by decide +kernel
private theorem ok39 : block39.all rowOK = true := by decide +kernel
private theorem ok40 : block40.all rowOK = true := by decide +kernel
private theorem ok41 : block41.all rowOK = true := by decide +kernel

private theorem allOK : table.all rowOK = true := by
  simp only [table, List.all_flatten, List.all_cons, List.all_nil, Bool.true_and,
    ok00, ok01, ok02, ok03, ok04, ok05, ok06, ok07, ok08, ok09,
    ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19,
    ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29,
    ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39,
    ok40, ok41]

private theorem indices : table.map Incidences.idx = List.finRange 168 := by decide +kernel

end EdgeCert

open EdgeCert in
/-- At every zero of the system, each vertex has four distinct unit-distance witnesses
(in the doubled, rescaled coordinates `X,Y`). -/
theorem unitWitnesses (u : V) (hF : qsys.eval u = 0) (i : Fin 168) :
    ∃ j : Fin 4 → Fin 168, Function.Injective j ∧
      ∀ k, (X u (j k) - X u i)^2 + 3*(Y u (j k) - Y u i)^2 = 4 := by
  have hi : i ∈ table.map Incidences.idx := indices ▸ List.mem_finRange i
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  have hc := List.all_eq_true.mp allOK p hp
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨fun k => (p.edges k).1, fun {a b} => hc.1 a b,
    fun k => edgeOK_sound u hF (hc.2 k)⟩

end E97Cert
