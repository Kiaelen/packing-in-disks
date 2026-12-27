import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 8198799550894344 8199952955259845 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 8199952955259845 8351913980414601 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 8198799550894344 8351913980414601 := .cut 8199952955259845 fragment7 fragment8
private theorem fragment10 : CheckedE 8351913980414601 8523760530345466 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 8523760530345466 8697117450344081 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 8351913980414601 8697117450344081 := .cut 8523760530345466 fragment10 fragment11
private theorem fragment13 : CheckedE 8198799550894344 8697117450344081 := .cut 8351913980414601 fragment9 fragment12
private theorem fragment14 : CheckedE 8697117450344081 8871151545811440 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 8871151545811440 9045015686107443 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 8697117450344081 9045015686107443 := .cut 8871151545811440 fragment14 fragment15
private theorem fragment17 : CheckedE 9045015686107443 9217436618207628 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 9217436618207628 9387247663151998 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 9387247663151998 9526462870408635 := .leaf (by decide +kernel)
private theorem fragment20 : CheckedE 9217436618207628 9526462870408635 := .cut 9387247663151998 fragment18 fragment19
private theorem fragment21 : CheckedE 9045015686107443 9526462870408635 := .cut 9217436618207628 fragment17 fragment20
private theorem fragment22 : CheckedE 8697117450344081 9526462870408635 := .cut 9045015686107443 fragment16 fragment21
private theorem fragment23 : CheckedE 8198799550894344 9526462870408635 := .cut 8697117450344081 fragment13 fragment22
private theorem fragment24 : CheckedE 9526462870408635 9537593969133376 := .leaf (by decide +kernel)
private theorem fragment25 : CheckedE 9537593969133376 9593640790446622 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 9526462870408635 9593640790446622 := .cut 9537593969133376 fragment24 fragment25
private theorem fragment27 : CheckedE 9593640790446622 9706938563999764 := .leaf (by decide +kernel)
private theorem fragment28 : CheckedE 9706938563999764 9842254166593017 := .leaf (by decide +kernel)
private theorem fragment29 : CheckedE 9593640790446622 9842254166593017 := .cut 9706938563999764 fragment27 fragment28
private theorem fragment30 : CheckedE 9526462870408635 9842254166593017 := .cut 9593640790446622 fragment26 fragment29
private theorem fragment31 : CheckedE 9842254166593017 9979419787190474 := .leaf (by decide +kernel)
private theorem fragment32 : CheckedE 9979419787190474 10110758547928564 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 9842254166593017 10110758547928564 := .cut 9979419787190474 fragment31 fragment32
private theorem fragment34 : CheckedE 10110758547928564 10232157119255322 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 10232157119255322 10340692658366304 := .leaf (by decide +kernel)
private theorem fragment36 : CheckedE 10340692658366304 10434336358370748 := .leaf (by decide +kernel)
private theorem fragment37 : CheckedE 10232157119255322 10434336358370748 := .cut 10340692658366304 fragment35 fragment36
private theorem fragment38 : CheckedE 10110758547928564 10434336358370748 := .cut 10232157119255322 fragment34 fragment37
private theorem fragment39 : CheckedE 9842254166593017 10434336358370748 := .cut 10110758547928564 fragment33 fragment38
private theorem fragment40 : CheckedE 9526462870408635 10434336358370748 := .cut 9842254166593017 fragment30 fragment39
private theorem fragment41 : CheckedE 8198799550894344 10434336358370748 := .cut 9526462870408635 fragment23 fragment40
private theorem fragment42 : CheckedE 10434336358370748 10511976496362712 := .leaf (by decide +kernel)
private theorem fragment43 : CheckedE 10511976496362712 10573542699536026 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 10434336358370748 10573542699536026 := .cut 10511976496362712 fragment42 fragment43
private theorem fragment45 : CheckedE 10573542699536026 10619957844897156 := .leaf (by decide +kernel)
private theorem fragment46 : CheckedE 10619957844897156 10652978775947528 := .leaf (by decide +kernel)
private theorem fragment47 : CheckedE 10573542699536026 10652978775947528 := .cut 10619957844897156 fragment45 fragment46
private theorem fragment48 : CheckedE 10434336358370748 10652978775947528 := .cut 10573542699536026 fragment44 fragment47
private theorem fragment49 : CheckedE 10652978775947528 10674858367468696 := .leaf (by decide +kernel)
private theorem fragment50 : CheckedE 10674858367468696 10688116459791824 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 10652978775947528 10688116459791824 := .cut 10674858367468696 fragment49 fragment50
private theorem fragment52 : CheckedE 10688116459791824 10695276347540543 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 10695276347540543 10698559128105016 := .leaf (by decide +kernel)
private theorem fragment54 : CheckedE 10698559128105016 10699719642328003 := .leaf (by decide +kernel)
private theorem fragment55 : CheckedE 10695276347540543 10699719642328003 := .cut 10698559128105016 fragment53 fragment54
private theorem fragment56 : CheckedE 10688116459791824 10699719642328003 := .cut 10695276347540543 fragment52 fragment55
private theorem fragment57 : CheckedE 10652978775947528 10699719642328003 := .cut 10688116459791824 fragment51 fragment56
private theorem fragment58 : CheckedE 10434336358370748 10699719642328003 := .cut 10652978775947528 fragment48 fragment57
private theorem fragment59 : CheckedE 10699719642328003 10699977329751293 := .leaf (by decide +kernel)
private theorem fragment60 : CheckedE 10699977329751293 10750065322653286 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 10699719642328003 10750065322653286 := .cut 10699977329751293 fragment59 fragment60
private theorem fragment62 : CheckedE 10750065322653286 10786041610523807 := .leaf (by decide +kernel)
private theorem fragment63 : CheckedE 10786041610523807 10797749713973855 := .leaf (by decide +kernel)
private theorem fragment64 : CheckedE 10750065322653286 10797749713973855 := .cut 10786041610523807 fragment62 fragment63
private theorem fragment65 : CheckedE 10699719642328003 10797749713973855 := .cut 10750065322653286 fragment61 fragment64
private theorem fragment66 : CheckedE 10797749713973855 10799877810413932 := .leaf (by decide +kernel)
private theorem fragment67 : CheckedE 10799877810413932 10823419877282283 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 10797749713973855 10823419877282283 := .cut 10799877810413932 fragment66 fragment67
private theorem fragment69 : CheckedE 10823419877282283 10829009393891038 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 10829009393891038 10850810692070106 := .leaf (by decide +kernel)
private theorem fragment71 : CheckedE 10850810692070106 10900000000000000 := .leaf (by decide +kernel)
private theorem fragment72 : CheckedE 10829009393891038 10900000000000000 := .cut 10850810692070106 fragment70 fragment71
private theorem fragment73 : CheckedE 10823419877282283 10900000000000000 := .cut 10829009393891038 fragment69 fragment72
private theorem fragment74 : CheckedE 10797749713973855 10900000000000000 := .cut 10823419877282283 fragment68 fragment73
private theorem fragment75 : CheckedE 10699719642328003 10900000000000000 := .cut 10797749713973855 fragment65 fragment74
private theorem fragment76 : CheckedE 10434336358370748 10900000000000000 := .cut 10699719642328003 fragment58 fragment75
theorem treeE0_1 : CheckedE 8198799550894344 10900000000000000 := .cut 10434336358370748 fragment41 fragment76

end Twelve.Ang
