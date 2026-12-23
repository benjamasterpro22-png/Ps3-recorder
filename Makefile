include $(PSL1GHT)/ppu_rules
TITLE	:= Truco Criollo
APPID	:= TRUC00001
CONTENTID := UP0001-$(APPID)_00-0000000000000000
CFLAGS	:= -O2 -Wall -mcpu=cell $(LIBPSL1GHT_INC)
all: source/cards.bin
	$(CC) $(CFLAGS) source/main.c -o truco.elf $(LIBPSL1GHT_LIB) -lrsx -lgcm_sys -lio -lsysutil -laudio -lnet -lsysmodule -lrt -llv2 -lm
	$(STRIP) truco.elf -o truco.strip.elf
	$(SPRX) truco.strip.elf
	mkdir -p pkg/USRDIR
	$(SELF_NPDRM) truco.strip.elf pkg/USRDIR/EBOOT.BIN $(CONTENTID)
	$(SFO) --title "$(TITLE)" --appid "$(APPID)" -f $(PS3DEV)/bin/sfo.xml pkg/PARAM.SFO
	cp $(PS3DEV)/bin/ICON0.PNG pkg/ICON0.PNG
	$(PKG) --contentid $(CONTENTID) pkg/ truco.pkg
