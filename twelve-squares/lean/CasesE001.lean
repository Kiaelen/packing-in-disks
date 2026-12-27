import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 6051045210089136 6077592882217774 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 6077592882217774 6104322032573853 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 6051045210089136 6104322032573853 := .cut 6077592882217774 fragment7 fragment8
private theorem fragment10 : CheckedE 6104322032573853 6131155593673510 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 6131155593673510 6158041564072189 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 6104322032573853 6158041564072189 := .cut 6131155593673510 fragment10 fragment11
private theorem fragment13 : CheckedE 6051045210089136 6158041564072189 := .cut 6104322032573853 fragment9 fragment12
private theorem fragment14 : CheckedE 6158041564072189 6184822511148997 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 6184822511148997 6211315772270877 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 6158041564072189 6211315772270877 := .cut 6184822511148997 fragment14 fragment15
private theorem fragment17 : CheckedE 6211315772270877 6237576182464927 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 6237576182464927 6262964664976751 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 6262964664976751 6286568019811962 := .leaf (by decide +kernel)
private theorem fragment20 : CheckedE 6237576182464927 6286568019811962 := .cut 6262964664976751 fragment18 fragment19
private theorem fragment21 : CheckedE 6211315772270877 6286568019811962 := .cut 6237576182464927 fragment17 fragment20
private theorem fragment22 : CheckedE 6158041564072189 6286568019811962 := .cut 6211315772270877 fragment16 fragment21
private theorem fragment23 : CheckedE 6051045210089136 6286568019811962 := .cut 6158041564072189 fragment13 fragment22
private theorem fragment24 : CheckedE 6286568019811962 6307013503931912 := .leaf (by decide +kernel)
private theorem fragment25 : CheckedE 6307013503931912 6338001190801211 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 6286568019811962 6338001190801211 := .cut 6307013503931912 fragment24 fragment25
private theorem fragment27 : CheckedE 6338001190801211 6367021885828218 := .leaf (by decide +kernel)
private theorem fragment28 : CheckedE 6367021885828218 6391890694310832 := .leaf (by decide +kernel)
private theorem fragment29 : CheckedE 6338001190801211 6391890694310832 := .cut 6367021885828218 fragment27 fragment28
private theorem fragment30 : CheckedE 6286568019811962 6391890694310832 := .cut 6338001190801211 fragment26 fragment29
private theorem fragment31 : CheckedE 6391890694310832 6417803798462148 := .leaf (by decide +kernel)
private theorem fragment32 : CheckedE 6417803798462148 6474185044603877 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 6391890694310832 6474185044603877 := .cut 6417803798462148 fragment31 fragment32
private theorem fragment34 : CheckedE 6474185044603877 6531447247716570 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 6531447247716570 6589268652031534 := .leaf (by decide +kernel)
private theorem fragment36 : CheckedE 6589268652031534 6647315921207103 := .leaf (by decide +kernel)
private theorem fragment37 : CheckedE 6531447247716570 6647315921207103 := .cut 6589268652031534 fragment35 fragment36
private theorem fragment38 : CheckedE 6474185044603877 6647315921207103 := .cut 6531447247716570 fragment34 fragment37
private theorem fragment39 : CheckedE 6391890694310832 6647315921207103 := .cut 6474185044603877 fragment33 fragment38
private theorem fragment40 : CheckedE 6286568019811962 6647315921207103 := .cut 6391890694310832 fragment30 fragment39
private theorem fragment41 : CheckedE 6051045210089136 6647315921207103 := .cut 6286568019811962 fragment23 fragment40
private theorem fragment42 : CheckedE 6647315921207103 6705164786630605 := .leaf (by decide +kernel)
private theorem fragment43 : CheckedE 6705164786630605 6761912037917623 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 6647315921207103 6761912037917623 := .cut 6705164786630605 fragment42 fragment43
private theorem fragment45 : CheckedE 6761912037917623 6815555923899881 := .leaf (by decide +kernel)
private theorem fragment46 : CheckedE 6815555923899881 6875905295629921 := .leaf (by decide +kernel)
private theorem fragment47 : CheckedE 6761912037917623 6875905295629921 := .cut 6815555923899881 fragment45 fragment46
private theorem fragment48 : CheckedE 6647315921207103 6875905295629921 := .cut 6761912037917623 fragment44 fragment47
private theorem fragment49 : CheckedE 6875905295629921 6935046501226693 := .leaf (by decide +kernel)
private theorem fragment50 : CheckedE 6935046501226693 6992541686941131 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 6875905295629921 6992541686941131 := .cut 6935046501226693 fragment49 fragment50
private theorem fragment52 : CheckedE 6992541686941131 7047931336069345 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 7047931336069345 7100724595394673 := .leaf (by decide +kernel)
private theorem fragment54 : CheckedE 7100724595394673 7150398721722752 := .leaf (by decide +kernel)
private theorem fragment55 : CheckedE 7047931336069345 7150398721722752 := .cut 7100724595394673 fragment53 fragment54
private theorem fragment56 : CheckedE 6992541686941131 7150398721722752 := .cut 7047931336069345 fragment52 fragment55
private theorem fragment57 : CheckedE 6875905295629921 7150398721722752 := .cut 6992541686941131 fragment51 fragment56
private theorem fragment58 : CheckedE 6647315921207103 7150398721722752 := .cut 6875905295629921 fragment48 fragment57
private theorem fragment59 : CheckedE 7150398721722752 7196483116265401 := .leaf (by decide +kernel)
private theorem fragment60 : CheckedE 7196483116265401 7238449618131629 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 7150398721722752 7238449618131629 := .cut 7196483116265401 fragment59 fragment60
private theorem fragment62 : CheckedE 7238449618131629 7275846525312226 := .leaf (by decide +kernel)
private theorem fragment63 : CheckedE 7275846525312226 7308203614923561 := .leaf (by decide +kernel)
private theorem fragment64 : CheckedE 7238449618131629 7308203614923561 := .cut 7275846525312226 fragment62 fragment63
private theorem fragment65 : CheckedE 7150398721722752 7308203614923561 := .cut 7238449618131629 fragment61 fragment64
private theorem fragment66 : CheckedE 7308203614923561 7335188922079887 := .leaf (by decide +kernel)
private theorem fragment67 : CheckedE 7335188922079887 7356679662300573 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 7308203614923561 7356679662300573 := .cut 7335188922079887 fragment66 fragment67
private theorem fragment69 : CheckedE 7356679662300573 7372860678619077 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 7372860678619077 7384269559265521 := .leaf (by decide +kernel)
private theorem fragment71 : CheckedE 7384269559265521 7391723212734729 := .leaf (by decide +kernel)
private theorem fragment72 : CheckedE 7372860678619077 7391723212734729 := .cut 7384269559265521 fragment70 fragment71
private theorem fragment73 : CheckedE 7356679662300573 7391723212734729 := .cut 7372860678619077 fragment69 fragment72
private theorem fragment74 : CheckedE 7308203614923561 7391723212734729 := .cut 7356679662300573 fragment68 fragment73
private theorem fragment75 : CheckedE 7150398721722752 7391723212734729 := .cut 7308203614923561 fragment65 fragment74
private theorem fragment76 : CheckedE 6647315921207103 7391723212734729 := .cut 7150398721722752 fragment58 fragment75
theorem treeE1_1 : CheckedE 6051045210089136 7391723212734729 := .cut 6647315921207103 fragment41 fragment76

end Twelve.Ang
