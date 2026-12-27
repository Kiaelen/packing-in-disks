import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 5060298490505081 5063183703113141 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 5063183703113141 5066204160062203 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 5060298490505081 5066204160062203 := .cut 5063183703113141 fragment7 fragment8
private theorem fragment10 : CheckedE 5066204160062203 5069366200930752 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 5069366200930752 5072676462465014 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 5066204160062203 5072676462465014 := .cut 5069366200930752 fragment10 fragment11
private theorem fragment13 : CheckedE 5060298490505081 5072676462465014 := .cut 5066204160062203 fragment9 fragment12
private theorem fragment14 : CheckedE 5072676462465014 5076138659831414 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 5076138659831414 5079763147699364 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 5072676462465014 5079763147699364 := .cut 5076138659831414 fragment14 fragment15
private theorem fragment17 : CheckedE 5079763147699364 5083553993897189 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 5083553993897189 5087522536010537 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 5087522536010537 5091673228006040 := .leaf (by decide +kernel)
private theorem fragment20 : CheckedE 5083553993897189 5091673228006040 := .cut 5087522536010537 fragment18 fragment19
private theorem fragment21 : CheckedE 5079763147699364 5091673228006040 := .cut 5083553993897189 fragment17 fragment20
private theorem fragment22 : CheckedE 5072676462465014 5091673228006040 := .cut 5079763147699364 fragment16 fragment21
private theorem fragment23 : CheckedE 5060298490505081 5091673228006040 := .cut 5072676462465014 fragment13 fragment22
private theorem fragment24 : CheckedE 5091673228006040 5096014430278679 := .leaf (by decide +kernel)
private theorem fragment25 : CheckedE 5096014430278679 5100554886952502 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 5091673228006040 5100554886952502 := .cut 5096014430278679 fragment24 fragment25
private theorem fragment27 : CheckedE 5100554886952502 5105303743493188 := .leaf (by decide +kernel)
private theorem fragment28 : CheckedE 5105303743493188 5110270565129002 := .leaf (by decide +kernel)
private theorem fragment29 : CheckedE 5100554886952502 5110270565129002 := .cut 5105303743493188 fragment27 fragment28
private theorem fragment30 : CheckedE 5091673228006040 5110270565129002 := .cut 5100554886952502 fragment26 fragment29
private theorem fragment31 : CheckedE 5110270565129002 5115465356117240 := .leaf (by decide +kernel)
private theorem fragment32 : CheckedE 5115465356117240 5120893506856902 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 5110270565129002 5120893506856902 := .cut 5115465356117240 fragment31 fragment32
private theorem fragment34 : CheckedE 5120893506856902 5126565500305571 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 5126565500305571 5132492290334940 := .leaf (by decide +kernel)
private theorem fragment36 : CheckedE 5132492290334940 5138685322885158 := .leaf (by decide +kernel)
private theorem fragment37 : CheckedE 5126565500305571 5138685322885158 := .cut 5132492290334940 fragment35 fragment36
private theorem fragment38 : CheckedE 5120893506856902 5138685322885158 := .cut 5126565500305571 fragment34 fragment37
private theorem fragment39 : CheckedE 5110270565129002 5138685322885158 := .cut 5120893506856902 fragment33 fragment38
private theorem fragment40 : CheckedE 5091673228006040 5138685322885158 := .cut 5110270565129002 fragment30 fragment39
private theorem fragment41 : CheckedE 5060298490505081 5138685322885158 := .cut 5091673228006040 fragment23 fragment40
private theorem fragment42 : CheckedE 5138685322885158 5145156558069467 := .leaf (by decide +kernel)
private theorem fragment43 : CheckedE 5145156558069467 5151918493271820 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 5138685322885158 5151918493271820 := .cut 5145156558069467 fragment42 fragment43
private theorem fragment45 : CheckedE 5151918493271820 5158977583829744 := .leaf (by decide +kernel)
private theorem fragment46 : CheckedE 5158977583829744 5166346888328201 := .leaf (by decide +kernel)
private theorem fragment47 : CheckedE 5151918493271820 5166346888328201 := .cut 5158977583829744 fragment45 fragment46
private theorem fragment48 : CheckedE 5138685322885158 5166346888328201 := .cut 5151918493271820 fragment44 fragment47
private theorem fragment49 : CheckedE 5166346888328201 5174040039215749 := .leaf (by decide +kernel)
private theorem fragment50 : CheckedE 5174040039215749 5182071268023158 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 5166346888328201 5182071268023158 := .cut 5174040039215749 fragment49 fragment50
private theorem fragment52 : CheckedE 5182071268023158 5190447588693385 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 5190447588693385 5199167469391101 := .leaf (by decide +kernel)
private theorem fragment54 : CheckedE 5199167469391101 5208253516954052 := .leaf (by decide +kernel)
private theorem fragment55 : CheckedE 5190447588693385 5208253516954052 := .cut 5199167469391101 fragment53 fragment54
private theorem fragment56 : CheckedE 5182071268023158 5208253516954052 := .cut 5190447588693385 fragment52 fragment55
private theorem fragment57 : CheckedE 5166346888328201 5208253516954052 := .cut 5182071268023158 fragment51 fragment56
private theorem fragment58 : CheckedE 5138685322885158 5208253516954052 := .cut 5166346888328201 fragment48 fragment57
private theorem fragment59 : CheckedE 5208253516954052 5217747726809869 := .leaf (by decide +kernel)
private theorem fragment60 : CheckedE 5217747726809869 5227686977752677 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 5208253516954052 5227686977752677 := .cut 5217747726809869 fragment59 fragment60
private theorem fragment62 : CheckedE 5227686977752677 5238092131083428 := .leaf (by decide +kernel)
private theorem fragment63 : CheckedE 5238092131083428 5249005348541656 := .leaf (by decide +kernel)
private theorem fragment64 : CheckedE 5227686977752677 5249005348541656 := .cut 5238092131083428 fragment62 fragment63
private theorem fragment65 : CheckedE 5208253516954052 5249005348541656 := .cut 5227686977752677 fragment61 fragment64
private theorem fragment66 : CheckedE 5249005348541656 5260440780507162 := .leaf (by decide +kernel)
private theorem fragment67 : CheckedE 5260440780507162 5272434583174108 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 5249005348541656 5272434583174108 := .cut 5260440780507162 fragment66 fragment67
private theorem fragment69 : CheckedE 5272434583174108 5285002308038983 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 5285002308038983 5298171418175711 := .leaf (by decide +kernel)
private theorem fragment71 : CheckedE 5298171418175711 5311957830350097 := .leaf (by decide +kernel)
private theorem fragment72 : CheckedE 5285002308038983 5311957830350097 := .cut 5298171418175711 fragment70 fragment71
private theorem fragment73 : CheckedE 5272434583174108 5311957830350097 := .cut 5285002308038983 fragment69 fragment72
private theorem fragment74 : CheckedE 5249005348541656 5311957830350097 := .cut 5272434583174108 fragment68 fragment73
private theorem fragment75 : CheckedE 5208253516954052 5311957830350097 := .cut 5249005348541656 fragment65 fragment74
private theorem fragment76 : CheckedE 5138685322885158 5311957830350097 := .cut 5208253516954052 fragment58 fragment75
theorem treeE2_1 : CheckedE 5060298490505081 5311957830350097 := .cut 5138685322885158 fragment41 fragment76

end Twelve.Ang
